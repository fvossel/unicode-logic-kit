"""TSTP/SZS: read prover output into the kit's :mod:`atp.protocol` vocabulary.

TPTP-family provers (Vampire, E, Prover9-successors, ...) report their result
through the **SZS ontology** (Sutcliffe's "Standard for Success" status
values) on a single stdout line:

    % SZS status <value> for <problem>[ : <free-text>]

and, when asked for a proof, print the derivation itself as a sequence of
annotated TSTP statements:

    fof(name, role, formula, inference(rule, [status(thm)], [parent, ...])).
    cnf(name, role, formula, inference(rule, [status(thm)], [parent, ...])).

This module is mostly the read side of both: :func:`extract_szs_status` pulls
the first status line out of raw prover output, :func:`szs_to_verdict_fields`
maps an SZS value onto :mod:`atp.protocol`'s ``(status, reason)`` pair, and
:func:`parse_tstp_derivation` turns the annotated fof/cnf lines into a proof
DAG of :class:`TstpStep` records (reusing :mod:`fol.tptp_input` to parse each
step's formula body back into the toolkit AST). :func:`to_tstp` is the write
side's one entry point — see its own docstring for what it serialises and
why that is narrower than "the kit's own resolution search": it turns an
already-:func:`~atp.resolution_check.verify_resolution_proof`-CERTIFIED
:class:`~atp.resolution_check.ResolutionDerivation` into the annotated
``cnf(...).`` text this module's own :func:`parse_tstp_derivation` reads back
(the round trip is the write side's own test oracle), regardless of who
built that derivation.

Sources (verified against the primary spec before writing this module):

* SZS status line syntax and the full ontology of values —
  https://tptp.org/UserDocs/SZSOntology/
* TSTP annotated-formula / ``inference(rule, info, parents)`` derivation
  syntax — https://tptp.org/UserDocs/QuickGuide/Derivations.html

Conjecture vs. refutation framing
----------------------------------
The SZS *success* branch splits into two parallel vocabularies depending on
whether the TPTP problem carries a ``conjecture`` role or not:

* **with a conjecture** (``Ax ⊢ C``): ``Theorem`` (all models of Ax model C),
  ``CounterSatisfiable`` (some model of Ax models ¬C — a genuine
  countermodel), ``ContradictoryAxioms`` (Ax alone has no model, so C follows
  vacuously by ex falso quodlibet).
* **without a conjecture** (a bare clause/axiom set): ``Unsatisfiable`` (Ax
  has no model) / ``Satisfiable`` (Ax has a model).

:func:`szs_to_verdict_fields` takes a ``query`` argument spelling out which
framing produced the SZS value, because the *same* Verdict status can follow
from *different* SZS values depending on it: a resolution-refutation route
that folds ``premises ∧ ¬conclusion`` into one clause set and asks "is this
unsatisfiable?" (``query="refutation"``) proves the entailment on
``Unsatisfiable``, whereas a direct-conjecture route (``query="conjecture"``)
proves it on ``Theorem``. Feeding a conjecture-framing status to a
refutation query (or vice versa) is a mismatch this module refuses to
resolve by guessing — it comes back ``(UNKNOWN, "incomplete")``, and any SZS
value entirely outside the recognised table comes back ``(UNKNOWN, None)``;
either way the raw SZS string itself is never lost — it is whatever the
caller already passed in, only the (status, reason) pair is decided here.
"""

import functools
import re
from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterator, List, Optional, Tuple

from ..fol._fol_nodes import constant_name_to_ascii, tptp_fold_first_letter
from ..fol._source_symbols import SourceSymbols
from ..fol._numeral_symbols import numeral_name, numeral_value, numerals_as_constants
from ..fol._tptp_symbols import check_symbols, is_tptp_boolean_atom
from ..fol.nodes import Atom, Constant, Function, Node, Number, Or
from ..fol.naming import ParsingError
from ..fol.tptp_input import TptpParsingError, parse_tptp_formula
from ._tptp_problem import (
    TptpNameMap, apply_reverse_tptp,
    _check_no_symbol_collisions, _is_fixed_atom, _is_tptp_safe, _separate_term_names,
    _Renamer, _predicate_base_case, _term_base_case,
)
from .protocol import ERROR, PROVED, REFUTED, UNKNOWN
from .resolution_check import ResolutionDerivation, _lit_key, verify_resolution_proof

__all__ = [
    "extract_szs_status", "szs_to_verdict_fields",
    "TstpStep", "TstpDerivation", "parse_tstp_derivation",
    "reverse_map_derivation",
    "relevant_premises_from_tstp",
    "to_tstp",
]

# ---------------------------------------------------------------------------
# extract_szs_status
# ---------------------------------------------------------------------------

# "% SZS status <value> for <problem>[ : free text]" — tolerant of extra
# leading comment characters and surrounding whitespace (some tools double
# the marker or indent it), and deliberately NOT anchored on "for ..." so a
# status line lacking the problem name still yields its value. The comment
# marker set is [%#]: Vampire/Zipperposition print "% SZS status ...",
# E prints "# SZS status ..." (E's TSTP comments use '#').
# A line starts at the text start or after ANY line break; (?m)^ alone only
# knows LF, so a bare-CR transcript would hide its status line.
_SZS_LINE_RE = re.compile(r"(?m)(?:^|(?<=\r))[ \t]*[%#]+[ \t]*SZS\s+status\s+(\S+)")


def extract_szs_status(output: str) -> Optional[str]:
    """Return the FIRST ``SZS status`` value found in ``output``, or ``None``.

    Args:
        output: raw stdout (or stdout+stderr) from a TPTP-family prover.

    Returns:
        The bare status token (e.g. ``"Theorem"``, ``"CounterSatisfiable"``,
        ``"GaveUp"``) from the first matching line, or ``None`` if the text
        has no ``SZS status`` line at all.
    """
    match = _SZS_LINE_RE.search(output)
    return match.group(1) if match else None


# ---------------------------------------------------------------------------
# szs_to_verdict_fields
# ---------------------------------------------------------------------------

# reason values reused from atp.protocol's UNKNOWN/ERROR vocabulary; see
# that module's docstring for what each one asserts.
_TIMEOUT = "timeout"
_BOUND_HIT = "bound_hit"
_INCOMPLETE = "incomplete"
_UNSUPPORTED = "unsupported"
_INFRA = "infra"

# Values shared by both framings: no-success outcomes and the SZS values
# that mean the same thing regardless of whether a conjecture was posed.
_COMMON = {
    "Timeout": (UNKNOWN, _TIMEOUT),
    "ResourceOut": (UNKNOWN, _BOUND_HIT),
    "GaveUp": (UNKNOWN, _INCOMPLETE),
    "Inappropriate": (UNKNOWN, _UNSUPPORTED),
    "Error": (ERROR, _INFRA),
    "InputError": (ERROR, _INFRA),
    "SyntaxError": (ERROR, _INFRA),
    # "no success value has ever been established for this problem" — the
    # prover said nothing informative; distinct from a hit budget.
    "Unknown": (UNKNOWN, None),
    # Reserved for open mathematical conjectures / accepted-on-faith results
    # (TPTP problem-library ratings, not something a live prover run
    # emits) — never seen from Vampire/E in practice, mapped honestly to
    # UNKNOWN rather than silently dropped.
    "Open": (UNKNOWN, None),
    "Assumed": (UNKNOWN, None),
}

# query="conjecture": Ax ⊢ C was posed directly (a "conjecture" role formula
# in the TPTP problem). See module docstring for the semantics.
_CONJECTURE_TABLE = {
    "Theorem": (PROVED, None),
    "CounterSatisfiable": (REFUTED, None),
    # Ax alone is inconsistent -> Ax ⊢ C holds for EVERY C (ex falso
    # quodlibet); a legitimate, if degenerate, proof of the entailment.
    "ContradictoryAxioms": (PROVED, None),
    # "Satisfiable"/"Unsatisfiable" are the NO-conjecture branch's success
    # values (see docstring); seeing them here means the problem this
    # status came from did not actually carry a conjecture the way the
    # caller's query claims — refuse to guess proved/refuted from it.
    "Satisfiable": (UNKNOWN, _INCOMPLETE),
    "Unsatisfiable": (UNKNOWN, _INCOMPLETE),
}

# query="refutation": the caller already folded premises ∧ ¬conclusion into
# one axiom/clause set with NO conjecture and asked "is this satisfiable?".
_REFUTATION_TABLE = {
    # No model of (premises ∧ ¬conclusion) -> the entailment holds.
    "Unsatisfiable": (PROVED, None),
    # A model of (premises ∧ ¬conclusion) exists -> a genuine countermodel.
    "Satisfiable": (REFUTED, None),
    # "Theorem"/"CounterSatisfiable"/"ContradictoryAxioms" are the
    # WITH-conjecture branch's values; seeing them under a refutation query
    # is the mirror-image mismatch of the case above.
    "Theorem": (UNKNOWN, _INCOMPLETE),
    "CounterSatisfiable": (UNKNOWN, _INCOMPLETE),
    "ContradictoryAxioms": (UNKNOWN, _INCOMPLETE),
}

def szs_to_verdict_fields(szs: str, *, query: str) -> Tuple[str, Optional[str]]:
    """Map an SZS status value onto ``atp.protocol``'s ``(status, reason)``.

    Args:
        szs: a bare SZS status token, e.g. from :func:`extract_szs_status`
            (``"Theorem"``, ``"CounterSatisfiable"``, ``"GaveUp"``, ...).
        query: which framing produced ``szs`` — ``"conjecture"`` (the prover
            was handed premises plus a ``conjecture``-role formula and asked
            to prove it) or ``"refutation"`` (the prover was handed
            ``premises ∧ ¬conclusion`` as one clause/axiom set with no
            conjecture and asked whether it is satisfiable). See the module
            docstring for why the same Verdict status follows from different
            SZS values under the two framings.

    Returns:
        A ``(status, reason)`` pair drawn from :mod:`atp.protocol`'s
        vocabulary. ``reason`` is only ever non-``None`` when
        ``status == UNKNOWN`` or ``status == ERROR``, matching
        :class:`atp.protocol.Verdict`'s contract.

    Raises:
        ValueError: ``query`` is neither ``"conjecture"`` nor ``"refutation"``.

    Any ``szs`` value this table does not recognise — including a
    recognised value fed the WRONG ``query`` (see module docstring) — comes
    back as ``(UNKNOWN, None)`` or ``(UNKNOWN, "incomplete")`` rather than a
    guessed proved/refuted; this function never invents a definitive verdict
    from an unfamiliar or mismatched SZS token.
    """
    if query == "conjecture":
        table, other_table = _CONJECTURE_TABLE, _REFUTATION_TABLE
    elif query == "refutation":
        table, other_table = _REFUTATION_TABLE, _CONJECTURE_TABLE
    else:
        raise ValueError(
            f"szs_to_verdict_fields: query must be 'conjecture' or 'refutation', got {query!r}")

    if szs in table:
        return table[szs]
    if szs in _COMMON:
        return _COMMON[szs]
    if szs in other_table:
        # Recognised, but only under the OTHER framing — an explicit
        # query/status mismatch (see module docstring); reported the same
        # as an unrecognised value except for the reason, so a caller that
        # logs UNKNOWN/incomplete can tell "mismatch" from "no info" apart
        # from the SZS string it already has in hand.
        return (UNKNOWN, _INCOMPLETE)
    return (UNKNOWN, None)


# ---------------------------------------------------------------------------
# TSTP derivation parsing
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TstpStep:
    """One annotated TSTP statement: ``language(name, role, formula, source).``

    Fields:

    ``name``
        the statement's TSTP name (``"f1"``, ``"c_0_7"``, a bare number, …),
        verbatim.
    ``language``
        ``"fof"`` or ``"cnf"`` (the only two this module reads — ``tff`` /
        ``thf`` lines are skipped, see :func:`parse_tstp_derivation`).
    ``role``
        the TSTP role verbatim (``"axiom"``, ``"plain"``,
        ``"negated_conjecture"``, ``"lemma"``, …), not validated against a
        fixed vocabulary.
    ``formula_text``
        the formula's TSTP source text, verbatim but for a comment inside it
        (which is a space here), always present regardless of whether it parsed.
    ``formula``
        ``formula_text`` parsed into a toolkit :class:`Node` via
        :func:`fol.tptp_input.parse_tptp_formula`, or ``None`` if that parse
        failed (a TSTP formula shape the grammar does not cover, e.g. one
        carrying ``$distinct`` or other constructs outside its scope), or a
        symbol of it would be read as one that another step of the derivation
        spells differently (``foo`` and ``'Foo'``) — the
        raw text is kept either way, nothing is lost.
    ``rule``
        the inference rule name from an ``inference(rule, info, parents)``
        source record, or ``None`` for a leaf statement (a ``file(…)``
        source, no source field at all, or a source form this module does not
        interpret, e.g. ``introduced(…)``).
    ``parents``
        names of the statements this one was derived from, read from an
        ``inference(…)`` source's parent list: every entry that is a name or a
        number, quoted or not, without the details an entry may carry
        (``f1:[bind(…)]``). An entry that is itself a compound term (e.g.
        ``theory(equality)``, or a prover's inline-nested ``inference(…)``
        parent) names no statement and is left out; empty for a leaf statement.
    """

    name: str
    language: str
    role: str
    formula_text: str
    formula: Optional[Node]
    rule: Optional[str]
    parents: Tuple[str, ...] = ()

    def to_dict(self) -> dict:
        """Serialise to a JSON-compatible dict (``formula`` via ``Node.to_dict``)."""
        return {
            "name": self.name,
            "language": self.language,
            "role": self.role,
            "formula_text": self.formula_text,
            "formula": self.formula.to_dict() if self.formula is not None else None,
            "rule": self.rule,
            "parents": list(self.parents),
        }


@dataclass(frozen=True)
class TstpDerivation:
    """An ordered sequence of :class:`TstpStep`, in the order they appeared."""

    steps: Tuple[TstpStep, ...]

    def to_dict(self) -> dict:
        """Serialise to a JSON-compatible dict."""
        return {"steps": [s.to_dict() for s in self.steps]}


# A "fof(" / "cnf(" statement start: the keyword must not be preceded by an
# identifier character (so it never fires inside a longer name), matched
# case-sensitively since TPTP keywords are lowercase by the standard.
_STMT_START_RE = re.compile(r"(?<![A-Za-z0-9_])(fof|cnf)\s*\(")

# The same, for the readers of a proof's axiom leaves, which must also see the typed
# statements (``tff`` / ``tcf``) a prover prints for a TF0 or TFA problem. The
# derivation reader keeps to ``fof`` / ``cnf``.
_TYPED_STMT_START_RE = re.compile(r"(?<![A-Za-z0-9_])(fof|cnf|tff|tcf)\s*\(")

_OPEN = "(["
_CLOSE = ")]"


# A '%' comment ends at the first line break of ANY convention: text handed
# over as a string (not read through a text-mode file) may use bare CR.
_LINE_BREAK_RE = re.compile(r"\r\n?|\n")


def _skip_comment(text: str, i: int, n: int) -> int:
    """If ``text[i:]`` starts a ``%`` line comment or ``/* */`` block comment,
    return the index just past it; otherwise return ``i`` unchanged."""
    if text[i] == "%":
        m = _LINE_BREAK_RE.search(text, i)
        return n if m is None else m.end()
    if text.startswith("/*", i):
        j = text.find("*/", i + 2)
        return n if j == -1 else j + 2
    return i


def _skip_quoted(text: str, i: int, n: int) -> int:
    """If ``text[i]`` opens a ``'...'`` or ``"..."`` TPTP quoted token
    (``\\`` escapes the next character), return the index just past its
    closing quote; otherwise return ``i`` unchanged."""
    quote = text[i]
    if quote not in ("'", '"'):
        return i
    j = i + 1
    while j < n and text[j] != quote:
        j += 2 if text[j] == "\\" else 1
    return min(j + 1, n)


def _iter_tstp_statements(text: str, *, typed: bool = False) -> Iterator[Tuple[str, str]]:
    """Yield ``(language, inner_text)`` for every top-level ``fof(...)./
    cnf(...).`` statement in ``text``, comments and quoted tokens skipped (with
    ``typed=True`` also the ``tff`` and ``tcf`` ones).

    ``inner_text`` is what stands between the statement's outer parentheses, with
    every comment replaced by a space: what the scanner passes over as layout (a
    comment, white space in front of the closing ``.``) is gone before the fields
    are read, so both read one text. Bracket depth is
    tracked over BOTH ``()`` and ``[]`` (TPTP variable/argument lists use
    ``[]``, and a naive parens-only count would mis-split on the commas
    inside one) so nested source/inference records are captured whole. A
    statement whose closing bracket is never followed by ``.`` (malformed
    input, or the text was truncated mid-statement) is silently skipped —
    :func:`parse_tstp_derivation` only ever sees whole statements.
    """
    n = len(text)
    i = 0
    start_re = _TYPED_STMT_START_RE if typed else _STMT_START_RE
    while i < n:
        c = text[i]
        if c in "%" or text.startswith("/*", i):
            i = _skip_comment(text, i, n)
            continue
        if c.isspace():
            i += 1
            continue
        match = start_re.match(text, i)
        if not match:
            i += 1
            continue
        k = match.end()          # just past the opening '('
        kept: List[str] = []     # the text up to ``since``, without its comments
        since = k
        depth = 1
        while k < n and depth > 0:
            c = text[k]
            if c == "%" or text.startswith("/*", k):
                kept += [text[since:k], " "]
                since = k = _skip_comment(text, k, n)
                continue
            if c in ("'", '"'):
                k = _skip_quoted(text, k, n)
                continue
            if c in _OPEN:
                depth += 1
            elif c in _CLOSE:
                depth -= 1
            k += 1
        p = k
        while p < n and (text[p].isspace() or _skip_comment(text, p, n) > p):
            p = p + 1 if text[p].isspace() else _skip_comment(text, p, n)
        if depth == 0 and p < n and text[p] == ".":
            yield match.group(1), "".join(kept) + text[since:k - 1]
            i = p + 1
        else:
            i = match.end()       # malformed: resume scanning past the keyword


def _split_top_level(s: str) -> List[str]:
    """Split ``s`` on commas at bracket-depth 0 (``()``/``[]``, quotes-aware)."""
    parts: List[str] = []
    buf: List[str] = []
    n = len(s)
    depth = 0
    i = 0
    while i < n:
        c = s[i]
        if c in ("'", '"'):
            j = _skip_quoted(s, i, n)
            buf.append(s[i:j])
            i = j
            continue
        if c in _OPEN:
            depth += 1
            buf.append(c)
            i += 1
            continue
        if c in _CLOSE:
            depth -= 1
            buf.append(c)
            i += 1
            continue
        if c == "," and depth == 0:
            parts.append("".join(buf))
            buf = []
            i += 1
            continue
        buf.append(c)
        i += 1
    parts.append("".join(buf))
    return [p.strip() for p in parts]


#: A word of a source record that is not quoted: a name, a number or a functor.
_SOURCE_WORD_RE = re.compile(r"[^\s()\[\],:'\"]+")


def _read_general_term(text: str) -> Optional[Tuple[str, Optional[str]]]:
    """Read ``word``, ``word(arguments)`` and either of them followed by ``:details`` (a
    ``<general_term>`` of TSTP, as sources and parent entries are written) into ``(word,
    arguments)``: ``arguments`` is the text between the parentheses, ``None`` without any. The
    details (``f1:[bind(X,$fot(a))]``: how the parent was used) are dropped. ``None`` when
    ``text`` has another shape.

    The word may be quoted, and only what stands outside the quotes is read as syntax:
    ``'rule (modus ponens)'`` is a name.
    """
    text = text.strip()
    n = len(text)
    word = _SOURCE_WORD_RE.match(text)
    end = _skip_quoted(text, 0, n) if text[:1] == "'" else 0 if word is None else word.end()
    if end == 0:
        return None
    k = end
    while k < n and text[k].isspace():
        k += 1
    arguments = None
    if k < n and text[k] == "(":
        start = k + 1
        depth = 0
        while k < n:
            if text[k] in ("'", '"'):
                k = _skip_quoted(text, k, n)
                continue
            depth += (text[k] in _OPEN) - (text[k] in _CLOSE)
            k += 1
            if depth == 0:
                break
        if depth != 0:
            return None
        arguments = text[start:k - 1]
        while k < n and text[k].isspace():
            k += 1
    if k < n and text[k] != ":":
        return None
    return text[:end], arguments


def _list_entries(text: str) -> Optional[List[str]]:
    """The entries of ``[...]``, or ``None`` when ``text`` is no list."""
    text = text.strip()
    if not (text.startswith("[") and text.endswith("]")):
        return None
    return [entry for entry in _split_top_level(text[1:-1]) if entry]


def _inference_record(source_text: Optional[str]) -> Optional[Tuple[Optional[str], Optional[List[str]]]]:
    """``(rule, parent entries)`` of an ``inference(rule, useful_info, parents)`` source, or
    ``None`` for any other source. The rule is the 1st field and the parents are the LAST one,
    in every arity TSTP writers use (2-field ``inference(rule, parents)`` too); the entries are
    ``None`` when that field is no list."""
    term = _read_general_term(source_text) if source_text else None
    if term is None or term[0] != "inference" or term[1] is None:
        return None
    fields = _split_top_level(term[1])
    return fields[0] or None, _list_entries(fields[-1])


def _parse_source(source_text: Optional[str]) -> Tuple[Optional[str], Tuple[str, ...]]:
    """Read a statement's 4th field into ``(rule, parents)``.

    Only the ``inference(rule, useful_info, parents)`` source form is
    interpreted (:func:`_inference_record`); the parents are the entries of its
    parent list that name a statement: a name or a number, quoted or not, with
    or without details. Any other source
    (``file(...)``, ``introduced(...)``, absent) yields ``(None, ())`` — this
    module does not guess a rule name for forms it was not asked to parse.
    """
    record = _inference_record(source_text)
    if record is None:
        return None, ()
    rule, entries = record
    terms = [_read_general_term(entry) for entry in entries or ()]
    return rule, tuple(term[0] for term in terms if term is not None and term[1] is None)


def parse_tstp_derivation(output: str) -> TstpDerivation:
    """Parse every top-level ``fof``/``cnf`` statement out of prover output.

    Args:
        output: raw prover stdout containing zero or more TSTP-annotated
            ``fof(...).``/``cnf(...).`` statements (interspersed with SZS
            status lines, banners, timing info, ... — all of that is
            skipped; only lines that are themselves whole ``fof``/``cnf``
            statements become a :class:`TstpStep`).

    Returns:
        A :class:`TstpDerivation` with one :class:`TstpStep` per statement,
        in source order. ``steps`` is empty (not an error) when ``output``
        contains no ``fof``/``cnf`` statement at all — e.g. a bare
        ``SZS status Theorem`` line with proof output not requested.
    """
    steps = []
    # The steps are one text, so they share one record of its symbols: foo in one step and
    # 'Foo' in another are two predicates, which the capitalising of a predicate's first
    # letter would make one (foo(a) and ~'Foo'(a) contradict each other only then).
    symbols = SourceSymbols("TPTP", TptpParsingError)
    for language, name, role, formula_text, source_text in _iter_statement_fields(output):
        try:
            formula: Optional[Node] = parse_tptp_formula(formula_text, symbols=symbols)
        except ParsingError:
            formula = None
        rule, parents = _parse_source(source_text)
        steps.append(TstpStep(
            name=name, language=language, role=role,
            formula_text=formula_text, formula=formula,
            rule=rule, parents=parents,
        ))
    return TstpDerivation(steps=tuple(steps))


# ---------------------------------------------------------------------------
# Rückweg: translate a derivation's formulas back to kit-level symbol names.
# ---------------------------------------------------------------------------

def reverse_map_derivation(derivation: TstpDerivation, mapping: TptpNameMap) -> TstpDerivation:
    """Return a copy of ``derivation`` with every step's ``formula`` rewritten
    from the sanitised TPTP-ASCII identifiers :func:`atp._tptp_problem
    .generate_tptp_problem_with_mapping` chose back to the original
    kit-level names, via ``mapping`` (see :func:`atp._tptp_problem
    .apply_reverse_tptp`).

    ``formula_text`` — the prover's own verbatim printed form of the step —
    is deliberately left UNTOUCHED: it stays a truthful record of exactly
    what the prover said, while ``formula`` becomes the structured form a
    caller actually wants to read symbol names off of. A step whose formula
    failed to parse (``formula is None``) passes through unchanged, and a
    symbol the prover introduced itself (a Skolem constant, a
    clausification name — ``sK1``, ``esk1_0``, ...) was never one of ours
    to begin with, so :func:`apply_reverse_tptp` leaves it exactly as
    printed rather than guessing at it.
    """
    new_steps = tuple(
        step if step.formula is None else
        TstpStep(name=step.name, language=step.language, role=step.role,
                 formula_text=step.formula_text,
                 formula=apply_reverse_tptp(step.formula, mapping),
                 rule=step.rule, parents=step.parents)
        for step in derivation.steps
    )
    return TstpDerivation(steps=new_steps)


# ---------------------------------------------------------------------------
# Premise relevance: which axiom-role leaves does a derivation's refutation
# actually rest on?
#
# This is a SEPARATE walk from parse_tstp_derivation/TstpStep.parents above,
# deliberately — _parse_source (and therefore TstpStep.parents) intentionally
# DROPS a parent-list entry that is itself a compound term (a prover's own
# unnamed, nested `inference(...)` sub-step, or a `theory(equality)` marker —
# pinned by test_nested_inference_parents_that_are_compound_terms_are_dropped
# in tests/test_tstp.py), which is the right choice for a proof-DAG *display*
# (an unnamed intermediate has nothing else to call it) but would silently
# UNDER-count a derivation's real axiom leaves for a relevance query: E's own
# output nests almost every real inference this way (administrative steps
# like fof_nnf/variable_rename that never get their own c_0_N name — see
# tests/fixtures/eprover_3_5_1_theorem.txt). So the functions below read the
# raw statement fields (_iter_statement_fields, which parse_tstp_derivation
# itself uses) rather than going through TstpStep, and recurse into nested
# inference(...) parent entries instead of dropping them.
# ---------------------------------------------------------------------------

def _iter_statement_fields(output: str, *, typed: bool = False
                           ) -> Iterator[Tuple[str, str, str, str, Optional[str]]]:
    """Yield ``(language, name, role, formula_text, source_text)`` for every top-level
    ``fof``/``cnf`` statement in ``output``; ``source_text`` is the unparsed 4th
    field, or ``None``. A statement with fewer than three fields is malformed and skipped.
    With ``typed=True`` the statements of a typed problem's proof (``tff`` / ``tcf``) are read
    too: the leaves of a TF0 or TFA proof are axioms like any other.
    """
    for language, inner in _iter_tstp_statements(output, typed=typed):
        fields = _split_top_level(inner)
        if len(fields) >= 3:
            yield language, fields[0], fields[1], fields[2], fields[3] if len(fields) > 3 else None


def _deep_ancestor_names(source_text: Optional[str]) -> Optional[FrozenSet[str]]:
    """Every statement name reachable from ``source_text`` (one statement's raw 4th field),
    descending into nested ``inference(...)`` parent-list entries instead of leaving them out
    the way :func:`_parse_source` does (see this section's module comment).

    An entry of a parent list is read by its grammar: a name or a number (with or without
    details) is a leaf name; an ``inference(rule, info, parents)`` entry and a list are
    descended into; a ``file(path, name)`` entry is an axiom of the problem cited without a
    statement of its own and is returned as that text (:func:`_walk_axiom_leaves` takes it as
    a leaf); ``theory(...)`` and ``introduced(...)`` are the prover's own and name no premise.
    ``None`` when an entry, or the parent list, is anything else: what it stands for is not
    known, and leaving it out would report too few premises.

    Returns an empty set for a non-``inference`` source (``file(...)``, no
    source field at all, ``introduced(...)``, ...) — that statement is a
    leaf itself, with no ancestors to report.
    """
    record = _inference_record(source_text)
    return frozenset() if record is None else _names_of_entries(record[1])


def _names_of_entries(entries: Optional[List[str]]) -> Optional[FrozenSet[str]]:
    """The names :func:`_deep_ancestor_names` reads from the entries of one parent list."""
    if entries is None:
        return None
    names: set = set()
    for entry in entries:
        found: Optional[FrozenSet[str]]
        term = _read_general_term(entry)
        if term is None:                            # a nested list, or a shape this does not read
            found = _names_of_entries(_list_entries(entry))
        elif term[1] is None:
            found = frozenset({term[0]})
        elif term[0] == "inference":
            found = _deep_ancestor_names(entry)
        elif term[0] == "file":
            found = frozenset({f"file({term[1]})"})
        elif _is_prover_made(term):
            found = frozenset()
        else:
            found = None
        if found is None:
            return None
        names |= found
    return frozenset(names)


def _is_prover_made(term: Tuple[str, Optional[str]]) -> bool:
    """Whether a source says the formula is the prover's own (a theory axiom, a definition, a
    tautology), so that it is no premise. An ``introduced(assumption, ...)`` is not: a proof
    that rests on an assumption rests on more than its premises."""
    word, arguments = term
    if word == "theory":
        return True
    return word == "introduced" and _split_top_level(arguments or "")[0] != "assumption"


def _is_false_formula(formula_text: str) -> bool:
    """Whether a statement's (raw, unparsed) formula text is ``$false``,
    modulo the surrounding whitespace/parentheses a prover's pretty-printer
    adds (``"($false)"``, ``"(\\n  $false)"``, ...) — the textual marker of
    a resolution refutation's SINK step, independent of whether the text
    happens to parse (:func:`parse_tptp_formula` does understand ``$false``,
    but this check is purely textual so it never depends on that grammar
    staying in sync)."""
    t = formula_text.strip()
    while t.startswith("(") and t.endswith(")"):
        inner = t[1:-1].strip()
        if inner == t:            # no progress -- stop, avoid looping forever
            break
        t = inner
    return t == "$false"


#: The roles of the goal's own statements: a leaf in one of them is no premise.
_GOAL_ROLES = frozenset({"conjecture", "negated_conjecture", "question"})


def _walk_axiom_leaves(start_names: List[str],
                       statements: Dict[str, Tuple[str, str, Optional[str]]]
                       ) -> Optional[FrozenSet[str]]:
    """Walk backward from every name in ``start_names`` through
    ``statements``'s (possibly nested) ``inference(...)`` ancestor chains
    down to the NAME of every reachable leaf that is not the goal's
    (:data:`_GOAL_ROLES`) and not the prover's own (:func:`_is_prover_made`). An axiom cited
    in place by its ``file(path, name)`` is a leaf under that text.

    Returns ``None`` when the walk reaches a cited name that ``statements``
    does not itself define (an incomplete derivation excerpt), or a parent list that is not
    understood (:func:`_deep_ancestor_names`) — refuse
    rather than guess, same contract as the caller.
    """
    axioms: set = set()
    stack = list(start_names)
    visited: set = set()
    while stack:
        name = stack.pop()
        if name in visited:
            continue
        visited.add(name)
        entry = statements.get(name)
        if entry is None:
            if name.startswith("file("):
                axioms.add(name)
                continue
            return None          # a cited name this module cannot resolve
        role, _formula_text, source_text = entry
        if _inference_record(source_text) is None:
            source = _read_general_term(source_text) if source_text else None
            if role not in _GOAL_ROLES and not (source is not None and _is_prover_made(source)):
                axioms.add(name)
            continue
        ancestors = _deep_ancestor_names(source_text)
        if ancestors is None:
            return None
        stack.extend(a for a in ancestors if a not in visited)
    return frozenset(axioms)


def _relevant_axiom_names(output: str) -> Optional[FrozenSet[str]]:
    """Walk ``output``'s derivation backward from its sink step(s) through
    the (possibly nested) ``inference(...)`` chain, down to every reachable
    ``axiom``-role leaf's NAME.

    The sinks are the steps whose formula text is ``$false`` — the final
    empty clause of a refutation (both the E-prover and Vampire fixtures in
    tests/test_tstp.py/eprover_3_5_1_*.txt end this way). A text with no
    ``$false`` step is not a refutation at all (E's Saturation report for a
    non-theorem, a truncated excerpt, ...), so there is nothing a premise
    could be relevant *to*: ``None``.

    What a non-``None`` result means: the leaves reachable from the sinks.
    Every ``$false`` step together with its ancestors is a derivation of the
    contradiction from exactly those leaves (plus the negated conjecture), so
    the reachable axioms are SUFFICIENT for the entailment — provided the
    prover's own inferences are sound, which is the trust this route already
    places in the prover's PROVED verdict. When a text holds several
    ``$false`` steps the union of their leaves is reported: each part is
    sufficient on its own, so the union is too. The set is therefore never
    an under-approximation of a sufficient set, but it is not claimed to be
    minimal.

    Returns ``None`` — refuse rather than guess, see this section's module
    comment — when: there is no ``fof``/``cnf`` statement in ``output`` at
    all; no step is ``$false``; two different statements have one name, so that a
    citation of it does not say which it means; or the walk reaches a cited name that is not
    itself defined anywhere in ``output`` (an incomplete derivation excerpt) or a
    parent entry it cannot interpret.
    A non-``None`` result is a genuine axiom-name set, even if empty (the
    negated conjecture alone was contradictory).
    """
    found = _refutation_leaves(output)
    return None if found is None else found[0]


def _refutation_leaves(output: str
                       ) -> Optional[Tuple[FrozenSet[str], Dict[str, Tuple[str, str, Optional[str]]]]]:
    """:func:`_relevant_axiom_names`' walk, with the statements it walked: ``(names,
    statements)`` where ``statements`` maps a statement's name to its ``(role,
    formula text, raw source)``, or ``None`` for the cases that function refuses."""
    statements: Dict[str, Tuple[str, str, Optional[str]]] = {}
    for _language, name, role, formula_text, source_text in _iter_statement_fields(output, typed=True):
        statement = (role, formula_text, source_text)
        if statements.setdefault(name, statement) != statement:
            return None          # which of the two a citation means is not known
    if not statements:
        return None

    sinks = [name for name, (_role, ftext, _src) in statements.items()
            if _is_false_formula(ftext)]
    if not sinks:
        return None
    names = _walk_axiom_leaves(sinks, statements)
    return None if names is None else (names, statements)


#: The names the fof writer gives the background axioms it adds on its own (the
#: non-emptiness line of a sort and the membership line of a sorted constant), for a
#: text whose problem has no name map to say so.
_BACKGROUND_NAME_RE = re.compile(r"^(?:nonempty_sort|sort_member)_\d+$")


def _premise_use_from_tstp(output: str, n_premises: int, name_map: Optional[TptpNameMap] = None,
                           *, eprover: bool = False
                           ) -> Optional[Tuple[Tuple[int, ...], Tuple[Tuple[str, str], ...]]]:
    """``(premises, background)`` of a refutation: the 0-based indices of the caller's
    premises its axiom leaves are, and the ``(name, meaning)`` of the background axioms
    the writer added on its own that it used — or ``None`` where
    :func:`relevant_premises_from_tstp` says ``None``.

    The names of the problem come from ``name_map.premises`` when the writer recorded
    them (``premise_names=``, or the default ``premise_<i>``), and are ``premise_1`` ...
    ``premise_<n_premises>`` otherwise. A leaf is one of the caller's premises when its
    printed name (:func:`~unicode_logic_kit.atp._writer_support.axiom_leaf_label`) is one of
    those names, and a background axiom when it is one the map records (without a record:
    one written ``nonempty_sort_<i>`` or ``sort_member_<i>``). Any other leaf, and any leaf
    that ``eprover=True`` cannot tell between two premises, makes the whole answer
    ``None``: the proof is not the one this problem's writer produced."""
    from ._writer_support import axiom_leaf_label, default_premise_names, match_premise_label

    found = _refutation_leaves(output)
    if found is None:
        return None
    leaf_names, statements = found
    # A problem with no premises records none, but its background facts are recorded all the same.
    recorded_map = name_map if name_map is not None and (
        bool(name_map.premises) or (n_premises == 0 and bool(name_map.background))) else None
    recorded = recorded_map is not None
    if recorded_map is not None:
        names = tuple(recorded_map.premises)
        if len(names) != n_premises:
            return None
        background = dict(recorded_map.background)
    else:
        names = default_premise_names(n_premises)
        background = {}
    indices: set = set()
    used_background: Dict[str, str] = {}
    for leaf in sorted(leaf_names):
        # An axiom cited in place has no statement: its own text is the source.
        label = axiom_leaf_label(leaf, statements[leaf][2] if leaf in statements else leaf)
        index = match_premise_label(label, names, eprover=eprover)
        if index is not None:
            indices.add(index)
        elif label in background:
            used_background[label] = background[label]
        elif not recorded and _BACKGROUND_NAME_RE.match(label):
            used_background[label] = ""
        else:
            return None
    return tuple(sorted(indices)), tuple(sorted(used_background.items()))


def relevant_premises_from_tstp(output: str, n_premises: int,
                                name_map: Optional[TptpNameMap] = None,
                                *, eprover: bool = False) -> Optional[Tuple[int, ...]]:
    """Which of the caller's premises does a TSTP derivation's refutation actually
    rest on?

    Walks backward from the derivation's sink step(s) through the (possibly
    nested) ``inference(...)`` chain via :func:`_relevant_axiom_names`, down
    to every reachable ``axiom``-role leaf. This is genuinely NOT
    the same walk as :func:`parse_tstp_derivation`'s ``TstpStep.parents``
    alone would give (see this section's module comment): a leaf hidden
    behind a prover's own nested, unnamed administrative inference would be
    silently lost by ``.parents`` alone, under-reporting the true premise set.

    Each leaf is read by the name the PROBLEM gave the axiom, which a prover prints back:
    E as the statement's name, Vampire (run with ``--output_axiom_names on``) in the
    second argument of the ``file(path, name)`` source of its numbered ``f<N>``
    statements. The problem's names are the premise names its writer recorded in
    ``name_map`` (``premise_names=``; see
    :func:`~unicode_logic_kit.atp._tptp_problem.generate_tptp_problem_with_mapping`), and
    ``premise_1`` ... ``premise_<n_premises>`` when ``name_map`` is ``None`` or holds none
    (a problem written with the defaults, or read from text alone). A leaf that is a
    background axiom the writer added on its own (the non-emptiness line of a sort, the
    membership line of a sorted constant: ``nonempty_sort_<i>``, ``sort_member_<i>``) is
    not a premise and is left out of the result, not a reason to answer ``None``;
    :func:`_premise_use_from_tstp` also says which of them were used.

    Args:
        output: raw prover stdout containing the TSTP derivation. It is read as the
            prover printed it: pass the text BEFORE any renaming of symbols back to the
            caller's names (a premise name is not a symbol and must not be rewritten).
        n_premises: how many premises the original call had.
        name_map: the :class:`~unicode_logic_kit.atp._tptp_problem.TptpNameMap` of the
            problem the prover was given, whose ``premises`` and ``background`` say what
            its lines were called.
        eprover: the output is E's, which reads a backslash and the character after it
            as one backslash and so prints an apostrophe of a premise name as a backslash
            (measured on E 3.5.1). A premise name is then matched as E prints it, and a
            leaf that two premise names would be printed as is not matched.

    Returns:
        A sorted tuple of 0-based indices into the caller's premise list, or
        ``None`` when the walk cannot be trusted — see
        :func:`_relevant_axiom_names`'s ``Returns`` for when THAT happens,
        plus: an axiom-role leaf whose name is neither a premise name nor a background
        name of the problem (this module's own generator was evidently not what produced
        ``output``), and a leaf named by more premises than one (``eprover=True``).
        ``None`` is always the honest "don't know", never a silently under-approximated
        subset — the kit's refuse-loudly rule; a wrong "premises used" answer is
        worse for an eval pipeline than an honest absence of one.
    """
    use = _premise_use_from_tstp(output, n_premises, name_map, eprover=eprover)
    return None if use is None else use[0]


def background_use_note(used: Tuple[Tuple[str, str], ...]) -> str:
    """The sentence for a PROVED verdict's ``detail`` that names the background facts a
    proof used, or ``""`` when it used none.

    ``used`` is the ``(name, meaning)`` pairs :func:`_premise_use_from_tstp` returns as
    its second item: the facts the problem writer added on its own for a sorted reading
    (the non-emptiness of a sort, the membership of a sorted constant). They are not
    premises of the caller's, which is why the sentence says so.
    """
    if not used:
        return ""
    facts = ", ".join(f"{name} ({meaning})" if meaning else name for name, meaning in used)
    return (f"; the proof used the background facts of the sorted reading, which are "
            f"not premises: {facts}")


# ---------------------------------------------------------------------------
# Hinweg: serialise a CERTIFIED ResolutionDerivation as annotated TSTP text —
# the write-side companion to parse_tstp_derivation above.
#
# Scope, precisely: this does NOT let the kit hand off proofs "it discovered"
# — atp.resolution.py's refute()/prove() return a bare bool and build no
# ResolutionDerivation trace, so there is no derivation object of the kit's
# OWN search to export. What this writer does serialise is whatever
# ResolutionDerivation the kit has independently CERTIFIED via
# atp.resolution_check.verify_resolution_proof, regardless of who
# constructed it (today: hand-authored fixtures, or a derivation transcribed
# from elsewhere and checked by the kit) — see :func:`to_tstp`'s Raises.
# ---------------------------------------------------------------------------

# Kit rule name -> TSTP inference-rule token. TSTP does not standardise this
# vocabulary (any stable string is spec-conformant, since it is purely
# informational — see the TPTP QuickGuide's own derivation grammar), so the
# tokens below are chosen to match what atp.tstp_check's VAMPIRE_CHECKED_RULES
# / EPROVER_CHECKED_RULES tables actually dispatch on, NOT the arbitrary
# strings a first pass at this mapping might reach for, because a token
# tstp_check does not recognise makes the emitted step come back "unchecked"
# by the independent second route rather than genuinely re-derived:
#
# - "resolve" -> "resolution": _check_tstp_resolve is a direct, unmodified
#   port of resolution_check._check_resolve_step, so the semantics match
#   exactly, not just generalize it.
# - "factor" -> "factoring": likewise a direct port of
#   resolution_check._check_factor_step.
# - "paramodulate" -> "superposition", NOT the more obvious "paramodulation"
#   (which tstp_check does not register in either checked-rule table at
#   all — it would come back unchecked): _check_tstp_superposition
#   generalizes resolution_check._check_paramodulate_step (same equation/
#   target/direction/position recipe, searched instead of trusted) and tries
#   both parent-role assignments, so it accepts a "paramodulate" step's
#   (equation, target) parent order either way.
# - "demodulate" -> "rw" (E's abbreviation for its rewrite/demodulation
#   rule; "forward_demodulation"/"backward_demodulation" dispatch to the
#   identical checker and would work equally well): _check_tstp_demodulation
#   generalizes resolution_check._check_demodulate_step (one-sided matching,
#   term-order-checked orientation) and, like the superposition checker
#   above, tries both parent orders.
# - "reflexivity" -> "equality_resolution", NOT "eq_resolution" (which does
#   not exist in tstp_check's vocabulary either — TSTP/Vampire's own name for
#   this rule is "equality_resolution", E's abbreviation "er"):
#   _check_tstp_equality_resolution generalizes
#   resolution_check._check_reflexivity_step (search over every negative
#   equality literal instead of trusting a stated eq_literal).
# - "truth_constants" -> "true_and_false_elimination": Vampire's own name for
#   dropping the literals that are false in every interpretation ($false and
#   ~$true) from a clause (captured live, Vampire 5.0.1: ``p | $false`` gives
#   ``p``, ``~p | q | ~$true`` gives ``~p | q``; see
#   tests/fixtures/tstp_check/vampire_true_and_false_elimination.txt).
#   _check_tstp_truth_constants re-derives it from ONE parent: the stated
#   clause is the parent without some literals, each of which is $false or
#   ~$true, and without any other literal.
#
# "input" has no entry here: an input step carries no inference(...) source
# at all (see to_tstp), matching how parse_tstp_derivation reads a leaf
# statement (TstpStep.rule is None) and how atp.tstp_check's "leaf" tier
# checks it (alpha-variant of a supplied premise, not a rule re-derivation).
_KIT_RULE_TO_TSTP: Dict[str, str] = {
    "resolve": "resolution",
    "factor": "factoring",
    "paramodulate": "superposition",
    "demodulate": "rw",
    "reflexivity": "equality_resolution",
    "truth_constants": "true_and_false_elimination",
}


def _collect_name_case_safe(renamer: _Renamer, name: str) -> None:
    """Like :meth:`atp._tptp_problem._Renamer.collect`, but ALSO requires
    ``name`` to already match this namespace's own round-trip-safe case
    convention (``renamer.case_fix(name) == name`` — uppercase-initial for
    predicates, lowercase-initial for terms) before treating it as an
    untouched identity.

    Why :meth:`_Renamer.collect`'s plain :func:`atp._tptp_problem
    ._is_tptp_safe` check is not enough here (a real, reviewer-found
    blocker): that check is case-INSENSITIVE (it only asks "is this ASCII
    and letter-initial", not "is this the case my namespace round-trips"),
    so it happily reserves e.g. a lower-case predicate ``"bar"`` or an
    upper-case-initial constant ``"Foo"`` AS ITSELF. But
    :meth:`~fol.nodes.Node.to_tptp` folds only the FIRST character on
    export, and :func:`fol.tptp_input._cap` UNCONDITIONALLY upper-cases a
    parsed predicate's first character on import (no compensating step
    exists for constants/functions at all) — so an identity-mapped name
    whose real first-letter case does not already match what the reader
    will reconstruct is never recoverable: ``apply_reverse_tptp`` comes back
    with a DIFFERENTLY-cased name than the one actually serialised, with no
    error anywhere (confirmed: a derivation-level ``Atom.predicate``/
    ``Constant.name`` is a plain, case-unchecked ``str`` field, and
    :func:`~atp.resolution_check.verify_resolution_proof` never inspects
    case, so nothing upstream of this function rules the input out).

    A name that fails this stricter test is routed through the exact same
    queued-for-synthesis path :meth:`_Renamer.collect` uses for a genuinely
    illegal name (``self._pending``), so it still gets a properly-cased,
    de-collided token — :meth:`_Renamer.finalize` already runs ``case_fix``
    on every synthesised base, so this only changes WHICH names go through
    that path, not the synthesis logic itself.
    """
    if name in renamer.mapping or name in renamer._pending:
        return
    if _is_tptp_safe(name) and renamer.case_fix(name) == name:
        renamer.used.add(renamer.render(name))
        renamer.mapping[name] = name
    else:
        renamer._pending.append(name)


def _collect_names_for_derivation(node: Node, predicates: _Renamer, terms: _Renamer) -> None:
    """The exact walk :func:`atp._tptp_problem._collect_names_for_tptp` does
    for the problem writers (equality and ``$true`` / ``$false`` are never
    renamed; the arithmetic operators and comparisons are ordinary symbols), routed
    through :func:`_collect_name_case_safe` instead of :meth:`_Renamer.collect`
    directly — see that function's docstring for why."""
    for n in node.walk():
        if isinstance(n, Atom):
            if not _is_fixed_atom(n, True):
                _collect_name_case_safe(predicates, n.predicate)
        elif isinstance(n, (Function, Constant)):
            _collect_name_case_safe(terms, n.name)


def _extend_name_map_for_derivation(
    derivation: ResolutionDerivation, name_map: Optional[TptpNameMap]
) -> TptpNameMap:
    """Return a :class:`TptpNameMap` that covers every predicate/function/
    constant name ``derivation`` actually uses, seeded from ``name_map``
    where the caller supplied one.

    Mirrors :func:`atp._tptp_problem._sanitize_for_tptp`'s own two-pass
    collect/finalize :class:`atp._tptp_problem._Renamer` split — the two
    namespaces (predicate; function+constant), the never-renamed
    infix/prefix/arithmetic exclusions, everything — but *seeds* each
    namespace's ``mapping``/``used`` from ``name_map`` first (a shallow copy;
    the caller's ``TptpNameMap`` is never mutated) instead of starting empty,
    and collects each name via :func:`_collect_name_case_safe` (through
    :func:`_collect_names_for_derivation`) rather than
    :meth:`~atp._tptp_problem._Renamer.collect` directly — see that
    function's docstring for the case-safety blocker this closes.
    ``name_map is None`` seeds nothing, so this reduces to exactly what
    :func:`_sanitize_for_tptp` would build from scratch, MODULO that same
    case-safety fix — the ``name_map`` argument's documented "``None``
    builds a fresh mapping" behaviour is this function's degenerate case,
    not a separate code path.

    This is what makes reusing a caller-supplied ``name_map`` actually SAFE:
    a symbol ``name_map`` already covers keeps exactly that spelling (the
    documented "identical spellings across a problem export and this proof"
    contract), while a symbol ``derivation`` uses that ``name_map`` does
    *not* cover — e.g. a Skolem constant introduced only in the proof, never
    in the problem the map was built from — is collected/finalised exactly
    as a fresh :func:`_sanitize_for_tptp` call would (modulo the case-safety
    fix above): an already-TPTP-legal, already-correctly-cased name passes
    through unchanged; anything else (non-ASCII, digit-leading, wrong-case,
    …) is synthesised a legal, correctly-cased token, de-collided against
    every token ``name_map`` already chose *and* every other symbol
    ``derivation`` uses. Previously :func:`_apply_forward_tptp` passed an
    uncovered name through completely unsanitised, which silently emitted
    illegal TSTP for exactly this scenario (a digit-leading or non-ASCII
    symbol absent from a caller's ``name_map``); this closes that gap before
    any text is ever rendered, so illegal TSTP can no longer reach
    :func:`to_tstp`'s output. A second, more subtle instance of the same
    root cause — a symbol that is TPTP-LEGAL but wrong-case, e.g. a
    lower-case predicate or an upper-case-initial constant — silently broke
    the round trip rather than the raw legality (see
    :func:`_collect_name_case_safe`); both are closed the same way, by
    routing the name through synthesis instead of identity.
    """
    predicates = _Renamer(prefix="p", render=tptp_fold_first_letter,
                         case_fix=_predicate_base_case)
    terms = _Renamer(prefix="n", case_fix=_term_base_case,
                     render=lambda n: tptp_fold_first_letter(constant_name_to_ascii(n)))
    if name_map is not None:
        predicates.mapping = dict(name_map.predicate)
        terms.mapping = dict(name_map.term)
        predicates.used = {predicates.render(token) for token in predicates.mapping.values()}
        terms.used = {terms.render(token) for token in terms.mapping.values()}
    literals = [literal for step in derivation.steps for literal in step.clause]
    for literal in literals:
        _collect_names_for_derivation(literal, predicates, terms)
    # A numeral is a constant of its own (see :mod:`atp._tptp_problem`): it is collected under
    # the name of its value, like the problem writers do, and recorded as a numeral. The map's own
    # terms are read along, so that a numeral of the one and a constant of the same spelling
    # of the other are refused like two of one text.
    committed: List[Node] = [] if name_map is None else [
        Atom("P", (Number(numeral_value(name)) if name in name_map.numerals else Constant(name),))
        for name in name_map.term]
    _, numerals = numerals_as_constants(literals + committed, where="to_tstp")
    for name in sorted(numerals):
        _collect_name_case_safe(terms, name)
    predicates.finalize()
    terms.finalize()
    return TptpNameMap(predicate=predicates.mapping, term=terms.mapping, numerals=numerals)


def _check_map_is_injective(name_map: TptpNameMap) -> None:
    """Refuse a map in which two symbols are written as one word.

    The map covers every symbol of the text, and with a reused ``name_map`` also symbols the text
    does not contain, whose words it commits to all the same: a derivation about ``foo`` next to a
    map that writes ``Foo`` as ``foo`` would otherwise come back as a derivation about ``Foo``. So
    the check runs over the map, by original names, after every step that writes to it.
    """
    symbols = [("predicate", tptp_fold_first_letter(token), name, "predicate")
               for name, token in name_map.predicate.items()]
    symbols += [("term", tptp_fold_first_letter(constant_name_to_ascii(token)), name,
                 "numeral" if name in name_map.numerals else "constant/function")
                for name, token in name_map.term.items()]
    check_symbols(symbols, where="to_tstp", subject="derivation")


def _apply_forward_tptp(node: Node, mapping: TptpNameMap) -> Node:
    """Translate ``node``'s predicate/function/constant names from kit-level
    to the sanitised TPTP-ASCII tokens ``mapping`` records — the forward
    companion to :func:`atp._tptp_problem.apply_reverse_tptp`, walking a
    :class:`Node` the exact same way
    :func:`atp._tptp_problem._sanitize_node_for_tptp` does for the problem writers
    (equality is never renamed; the arithmetic operators and comparisons are
    ordinary symbols, and a numeral is the constant of the word ``mapping`` records
    for its value).

    A name absent from ``mapping`` is left exactly as it is — safe ONLY
    because :func:`to_tstp` always calls this with a ``mapping`` already
    extended by :func:`_extend_name_map_for_derivation`, which guarantees
    every predicate/function/constant name ``node`` can possibly carry (it
    walks the very same ``derivation.steps`` this ``node`` came from) is
    already present, sanitised (and correctly CASED — see
    :func:`_collect_name_case_safe`) if it needed to be. This passthrough
    branch is exercised only by a name that is both already-TPTP-legal AND
    already in this namespace's own round-trip-safe case (mapped to itself
    by :func:`_collect_name_case_safe`), never by a name genuinely missing
    from ``mapping`` or one whose case would not survive the reader's own
    first-letter fold/cap — do not call this directly with a hand-built or
    otherwise unextended ``mapping``. :func:`to_tstp` also checks the whole
    ``mapping`` (:func:`_check_map_is_injective`), so two distinct symbols
    that render to the same token are caught, not silently merged, even when
    one of the two lives only in a reused ``name_map`` and never appears in
    ``derivation`` itself.
    """
    if isinstance(node, Atom):
        if _is_fixed_atom(node, True):
            pred = node.predicate
        else:
            pred = mapping.predicate.get(node.predicate, node.predicate)
        return Atom(pred, tuple(_apply_forward_tptp(a, mapping) for a in node.args))
    if isinstance(node, Function):
        return Function(mapping.term.get(node.name, node.name),
                        tuple(_apply_forward_tptp(a, mapping) for a in node.args))
    if isinstance(node, Constant):
        return Constant(mapping.term.get(node.name, node.name))
    if isinstance(node, Number):
        # A numeral is a constant (the problem writers' reading): the word the map has for
        # its value. (A clause has no counting bound, so every Number here is a term.)
        name = numeral_name(node.value)
        if name in mapping.numerals:
            return Constant(mapping.term[name])
        return node
    return node.map_children(lambda c: _apply_forward_tptp(c, mapping))


def _render_clause_tptp(clause: FrozenSet[Node], mapping: TptpNameMap) -> List[Node]:
    """Sanitise every literal of ``clause`` via ``mapping``
    (:func:`_apply_forward_tptp`), in :func:`atp.resolution_check._lit_key`
    order — the same deterministic literal ordering
    :func:`atp.resolution_check.render_resolution_proof` already uses, so
    :func:`to_tstp`'s output is reproducible run to run regardless of
    ``frozenset`` iteration order. Returns the sanitised literal Nodes, not
    yet rendered to text — :func:`to_tstp` both joins them with ``Node
    .to_tptp()`` for the emitted line AND collects them (still as Nodes)
    for the whole-derivation collision check, so keeping this a Node list
    avoids parsing the emitted text back just to check it.
    """
    return [_apply_forward_tptp(lit, mapping) for lit in sorted(clause, key=_lit_key)]


def to_tstp(derivation: ResolutionDerivation, *, name_map: Optional[TptpNameMap] = None) -> str:
    """Serialise a CERTIFIED :class:`~atp.resolution_check.ResolutionDerivation`
    as annotated TSTP ``cnf(...).`` text — the write-side companion to
    :func:`parse_tstp_derivation` above (see this section's module comment
    for the precise, narrower-than-it-sounds scope this covers).

    One line per step, in :attr:`~atp.resolution_check.ResolutionDerivation
    .steps` order (already 1-indexed, matching each step's position):

    - ``rule == "input"``: ``cnf(c<index>, plain, <clause>).`` — no source
      annotation at all, matching how :func:`parse_tstp_derivation` treats a
      leaf statement (``TstpStep.rule is None`` for one with no ``source``
      field).
    - otherwise: ``cnf(c<index>, plain, <clause>, inference(<rule>,
      [status(thm)], [c<p>, ...])).``, ``<rule>`` from :data:`_KIT_RULE_TO_TSTP`
      and ``<p>`` ranging over ``step.parents`` in citation order.

    ``<clause>`` is ``$false`` for the empty clause, else its literals in
    :func:`atp.resolution_check._lit_key` order (matching
    :func:`~atp.resolution_check.render_resolution_proof`'s own literal
    ordering, for reproducible output) joined by ``" | "``, each rendered via
    :meth:`~fol.nodes.Node.to_tptp` after its symbols have been made
    TPTP-ASCII-legal exactly as :func:`atp._tptp_problem
    .generate_tptp_problem_with_mapping` does its own premises/conclusion
    (:func:`atp._tptp_problem._sanitize_for_tptp`, then
    :func:`atp._tptp_problem._check_no_symbol_collisions` over the sanitised
    result — see :func:`_apply_forward_tptp`'s docstring). A literal that is the
    nullary atom ``$true`` / ``$false`` (TPTP's own propositions, which this kit's
    reader produces) is written verbatim and is no symbol of the derivation's.

    **A predicate and a function/constant that render as the same word** (the
    class ``Agent`` and the role function ``agent``: ``agent(agent(a))``) are
    separated exactly as the ``fof`` writer separates them
    (:func:`atp._tptp_problem._separate_term_names`): the term side becomes
    ``agent_term``, over the literals of the WHOLE derivation, with or without
    a ``name_map``. A ``name_map`` that already carries the separation (one
    from :func:`atp._tptp_problem.generate_tptp_problem_with_mapping`) keeps
    its spelling; without one the same recipe is applied here, so the text is
    the same either way. The replacement depends only on WHICH symbols occur,
    never on their order, and :func:`reverse_map_derivation` with the final map
    (:func:`_to_tstp_with_mapping` returns it) restores the original names.

    **A numeral and the arithmetic symbols.** As in the problem writers, a numeral is a
    constant (written under the word the map has for its value, ``n1`` for ``1`` and
    ``1.0``) and ``+ - * /`` and ``< > ≤ ≥`` are ordinary symbols, never TPTP's number
    literals and dollar words, which a prover reads as arithmetic. The final map records
    them, and :func:`reverse_map_derivation` hands ``n1`` back as ``Number(1)``.

    Args:
        derivation: the derivation to serialise. MUST already satisfy
            :func:`atp.resolution_check.verify_resolution_proof` (see
            Raises) — this writer never serialises an uncertified
            derivation, loudly.
        name_map: an optional, already-built :class:`atp._tptp_problem
            .TptpNameMap` to reuse instead of sanitising ``derivation``'s own
            symbols from scratch — for a derivation over a problem some
            caller already exported via :func:`atp._tptp_problem
            .generate_tptp_problem_with_mapping`, passing that call's
            returned mapping here keeps every shared symbol's TPTP spelling
            identical between the problem file and this proof (e.g. so a
            caller's own :func:`atp.tstp_check.check_tstp_derivation` call
            can compare against premises in the SAME sanitised namespace).
            A symbol ``derivation`` uses that this mapping does NOT cover
            (e.g. a Skolem constant introduced only in the proof, never in
            the problem the mapping was built from) is still sanitised, not
            passed through unchanged — :func:`_extend_name_map_for_derivation`
            extends a copy of ``name_map`` with exactly those symbols before
            any text is rendered, so an uncovered non-ASCII or digit-leading
            name can never reach the output unsanitised. The same extension
            ALSO re-sanitises a symbol that is TPTP-legal but wrong-case for
            its namespace (a lower-case predicate, an upper-case-initial
            constant/function) instead of passing it through as an identity
            — an already-legal name only ever keeps its exact spelling when
            that spelling would also survive :func:`parse_tstp_derivation`'s
            own read-back unchanged (see :func:`_collect_name_case_safe`),
            so the round trip this module's own docstring advertises holds
            for every symbol, not only already-correctly-cased ones. When
            omitted, a fresh mapping is built from exactly the symbols
            ``derivation.steps`` uses (the same extension function, seeded
            with nothing — equivalent to :func:`atp._tptp_problem
            ._sanitize_for_tptp`, modulo that same case fix) — an
            already-TPTP-legal, already-correctly-cased name (the common
            case for the kit's own ASCII test fixtures, whose predicates are
            conventionally upper-case-initial and whose constants are
            conventionally lower-case-initial) maps to itself, so the
            emitted text is byte-identical to what
            :meth:`~fol.nodes.Node.to_tptp` alone would have produced.

    Returns:
        The derivation's TSTP text, one ``cnf(...).`` statement per line,
        each newline-terminated (``""`` for an empty ``derivation.steps``).

    Raises:
        ValueError: ``verify_resolution_proof(derivation)`` does not accept
            ``derivation`` — this writer serialises only what the kit has
            independently CERTIFIED (see this section's module comment); a
            derivation research code, a human, or another prover produced
            must be checked FIRST, exactly as any other consumer of
            :mod:`atp.resolution_check` is required to.
        NotImplementedError: two distinct kit-level symbol names would
            render as the same TPTP identifier, naming both: decided over the
            final map (:func:`_check_map_is_injective`), so a
            collision between a symbol reused from ``name_map`` and one
            ``derivation`` introduces is caught too, not only a collision
            entirely within ``derivation``. A numeral of the one and a constant
            spelled like it in the other (``1`` and ``'1'``) are two symbols and
            are refused like the problem writers refuse them.
    """
    return _to_tstp_with_mapping(derivation, name_map)[0]


def _to_tstp_with_mapping(derivation: ResolutionDerivation,
                          name_map: Optional[TptpNameMap] = None
                          ) -> Tuple[str, TptpNameMap]:
    """:func:`to_tstp`, also returning the FINAL :class:`TptpNameMap`: the
    caller's ``name_map`` (or a fresh one) extended with every symbol the
    derivation introduces AND with the function/constant renames that separate
    them from a predicate rendered as the same word
    (:func:`atp._tptp_problem._separate_term_names`). It is what
    :func:`reverse_map_derivation` needs to restore the original names from the
    text this returns when no ``name_map`` was given."""
    check = verify_resolution_proof(derivation)
    if not check.ok:
        raise ValueError(
            f"to_tstp: derivation is not certified by verify_resolution_proof "
            f"({check.error}); this writer only serialises a derivation the "
            f"kit has independently checked, never an unverified one"
        )

    name_map = _extend_name_map_for_derivation(derivation, name_map)

    sanitised_by_index: Dict[int, List[Node]] = {
        step.index: _render_clause_tptp(step.clause, name_map)
        for step in derivation.steps
    }
    # One node per CLAUSE, so that the variables of a clause are one scope: the
    # writers check variables per formula (``x`` and ``X`` are one TPTP variable),
    # and the literals of a clause are one formula, not several.
    _check_map_is_injective(name_map)
    _check_no_symbol_collisions(
        [functools.reduce(Or, literals) for literals in sanitised_by_index.values() if literals],
        where="to_tstp", subject="derivation",
    )

    # A function/constant that renders as a predicate's word is renamed on the
    # term side, over every literal of the derivation at once (the fof writer's
    # own pass), then the literals are handed back to their clauses in order.
    flat = [lit for step in derivation.steps for lit in sanitised_by_index[step.index]]
    flat, name_map = _separate_term_names(flat, name_map)
    _check_map_is_injective(name_map)
    position = 0
    for step in derivation.steps:
        count = len(sanitised_by_index[step.index])
        sanitised_by_index[step.index] = flat[position:position + count]
        position += count

    lines: List[str] = []
    for step in derivation.steps:
        literals = sanitised_by_index[step.index]
        clause_text = "$false" if not literals else " | ".join(lit.to_tptp() for lit in literals)
        if step.rule == "input":
            lines.append(f"cnf(c{step.index}, plain, {clause_text}).")
        else:
            rule_name = _KIT_RULE_TO_TSTP[step.rule]
            parents = ", ".join(f"c{p}" for p in step.parents)
            lines.append(
                f"cnf(c{step.index}, plain, {clause_text}, "
                f"inference({rule_name}, [status(thm)], [{parents}]))."
            )
    return "".join(line + "\n" for line in lines), name_map
