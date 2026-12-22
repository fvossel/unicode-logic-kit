"""Repair layer over :mod:`unicode_logic_kit.fol.tptp_input` for LLM-generated TPTP.

LLM-generated TPTP fails on pure SYNTAX often enough to be worth repairing
rather than retrying — a syntax rejection costs a whole generation attempt.
Three shapes account for nearly all of it:

  1. **Biimplication structure error** — the LLM writes
     ``predicate(x) <=> condition1 & condition2`` and a strict downstream
     parser (gavel) rejects it for lacking explicit brackets around the
     right side.
  2. **Invalid predicate name** — a chemical name used as a
     predicate/function symbol starts with a digit or contains characters TPTP
     forbids in a bare ``lower_word`` (hyphens, commas, parentheses — e.g. a
     stereodescriptor prefix like ``(2S)`` or a positional prefix like
     ``1,2-``). Renaming such a name to a plain camelCase identifier
     *loses* exactly the chemical information those characters encode and
     severs the link back to the ChEBI class; TPTP single-quoting
     (``'1,2-diacyl-sn-glycero-3-phosphocholine'``) keeps both.
  3. **Unbound variable error** — e.g.
     ``threeOxoSteroid(X) <=> (steroid & ?[A1,A2]: (c(A1) & o(A2))))``: ``X``
     on the left never occurs on the right. The conservative fix drops the
     argument (``threeOxoSteroid <=> …``) precisely because the definition is
     a 0-ary, molecule-level property, not a property of some individual
     ``X`` — and this shape is NOT reliably fixable by a parser heuristic in
     general.

This module's premise (verified against :func:`parse_tptp_formula` before
writing a line here): the kit's own Lark TPTP grammar already ACCEPTS all
three shapes — case 1 by having the same precedence ladder gavel wants made
explicit, case 2 via its single-quoted-atom (``SQ``) token, case 3 by simply
leaving the variable free in the AST rather than rejecting it. So repairing is
not "write a smarter TPTP parser"; it is: parse with the grammar the kit
already has, look at what came out, and turn that into gavel-compatible text
— or, for case 2 alone (the one shape the grammar cannot even tokenise
unquoted), a narrow, auditable text rewrite BEFORE parsing.

Public API
----------
:func:`repair_tptp_formula` — repair one bare TPTP formula, returning a
:class:`RepairResult` (``ok``, ``formula``, ``repaired_text``, ``issues``,
``changed``). :func:`repair_tptp_problem` — the same over a whole
``fof(name, role, formula).`` file, formula by formula, preserving every
statement's name/role/comments and touching only the formula span that needed
it.

Hard limits (refuse rather than silently reinterpret)
-------------------------------------------------------
* Case 2's raw-text detector is a narrow, two-shape heuristic (see
  :func:`_find_invalid_names`), not a general TPTP-syntax-error corrector: genuinely
  broken input (e.g. unbalanced parentheses) that isn't explained by an
  unquoted invalid name is reported ``ok=False`` with the parser's own
  diagnosis, never guessed at. A comma inside an argument list separates two
  arguments: ``q(X,Foo(Y))`` has ``Foo`` to quote and not ``X,Foo``, and a run
  that can be read as one name or as several arguments (``p(1,2-diol(X))``) is
  reported ``ok=False``, naming it, so that the author quotes what was meant.
* Case 3's fix is applied ONLY with ``close_free_variables=True`` (default
  ``False``: report, don't touch), and even then only the narrow
  ``predicate(X) <=> …`` / ``predicate(X) => …`` shape (exactly: the free
  variable is the sole argument of the definiendum on the LEFT, and does not
  recur on the right) gets the meaning-preserving argument-drop; anything
  else gets the standard, well-understood universal closure (∀-wrap every
  free variable) — never a guess at what the author meant that could go
  either way.
* A name comes back exactly as the text spells it, quoted where TPTP needs
  quotes: no case folding, no transliteration, no lost character. The kit
  capitalises the first letter of a predicate, so the spelling is not in the AST;
  it is in the record the reader keeps of the text it read
  (:class:`~unicode_logic_kit.fol._source_symbols.SourceSymbols`), which has it per
  predicate: in ``foo('Foo')`` the predicate is the bare ``foo``, whatever a
  constant is called.
* Two predicates that the AST could not keep apart are never written as one.
  ``foo`` next to ``'Foo'``, and ``Foo`` next to ``foo`` (which quoting would turn
  into that pair), are reported ``ok=False`` with a ``"name_collision"`` issue,
  and so is a quoted name that would become a word with a meaning (``'='``,
  ``'$true'``): the reader refuses both, by name.
* The formula of a ``cnf`` statement is a flat disjunction of literals whose
  variables are universal already. It is written as one, with no brackets inside
  and no quantifier, and its variables are not reported as unbound.
"""

import re
from dataclasses import dataclass
from types import MappingProxyType
from typing import Mapping, Optional, Tuple

from ._fol_nodes import (
    TPTP_FUNCTION_WORDS, TPTP_PREDICATE_WORDS, _number_text, _tptp_word,
)
from ._source_symbols import SourceSymbols
from ._tptp_symbols import truth_constant_word
from .naming import ParsingError
from .nodes import (
    Node, Variable, Constant, Number, Function,
    Atom, Not, And, Or, Xor, Implies, Iff, Quantifier,
    free_variables,
)
from .tptp_input import (
    TptpParsingError, parse_tptp_formula, _functor_name, _universal_closure,
)

__all__ = [
    "Issue", "RepairResult", "repair_tptp_formula",
    "ProblemRepairEntry", "ProblemRepairResult", "repair_tptp_problem",
    "TptpRepairError",
]


class TptpRepairError(Exception):
    """Raised when :func:`repair_tptp_problem` cannot even locate statement
    boundaries in a ``fof(...)``/``cnf(...)`` file (malformed wrapper) — a
    structural problem this module refuses to guess through, distinct from a
    per-formula syntax issue (which :func:`repair_tptp_formula` reports
    instead of raising)."""


@dataclass(frozen=True)
class Issue:
    """One diagnostic from a repair pass.

    ``kind`` is one of ``"bracket_normalisation"``, ``"invalid_predicate_name"``,
    ``"free_variable"``, ``"syntax_error"`` (input :func:`repair_tptp_formula`
    could not turn into a valid formula at all), or ``"name_collision"`` (the
    AST could not keep a name of the text apart from another one, or from a word
    it gives a meaning — see the module docstring's hard
    limits). ``suggestion`` is optional and, when present, is the concrete
    text that either WAS applied (``changed=True``) or COULD be applied by
    opting in to the relevant flag.
    """

    kind: str
    message: str
    suggestion: Optional[str] = None

    def to_dict(self) -> dict:
        return {"kind": self.kind, "message": self.message, "suggestion": self.suggestion}


@dataclass(frozen=True)
class RepairResult:
    """Outcome of :func:`repair_tptp_formula`.

    ``ok``: a valid :class:`Node` was produced (either the input already
    parsed, or a case-2 text rewrite made it parse). ``False`` only for
    genuinely unrepairable syntax — see the module docstring's hard limits.
    Note ``ok=True`` does NOT mean issue-free: an unclosed free variable
    (case 3, default ``close_free_variables=False``) still yields
    ``ok=True`` with a ``"free_variable"`` issue, because the AST is
    perfectly valid — the kit just refuses to guess how to close it.

    ``formula``: the repaired AST (``None`` iff ``ok`` is ``False``). For the clause of a
    ``cnf`` statement it is the universal closure of the literals, which is what the
    statement says.

    ``repaired_text``: canonical, gavel-compatible TPTP — fully bracketed (a clause:
    flat), every name that needs quoting quoted — that re-parses to ``formula``
    exactly, a clause inside its ``cnf(...)`` statement
    (see :func:`repair_tptp_formula`'s docstring for the precedence
    argument backing this for case 1). Equal to the ORIGINAL input text when
    ``ok`` is ``False`` (nothing is ever silently rewritten into something
    unverified).

    ``issues``: every :class:`Issue` found, in detection order (name issues,
    then free-variable issues; bracket normalisation — if any — is implicit
    in whether ``repaired_text`` differs and is reported explicitly too).

    ``changed``: whether ``repaired_text`` differs from ``text`` (whitespace
    collapsed away — pure reformatting is not "changed").
    """

    ok: bool
    formula: Optional[Node]
    repaired_text: str
    issues: Tuple[Issue, ...]
    changed: bool

    def to_dict(self) -> dict:
        return {
            "ok": self.ok,
            "formula": self.formula.to_dict() if self.formula is not None else None,
            "repaired_text": self.repaired_text,
            "issues": [i.to_dict() for i in self.issues],
            "changed": self.changed,
        }


# ---------------------------------------------------------------------------
# Case 2 — invalid predicate/function/constant names: raw-text detection
# ---------------------------------------------------------------------------
#
# tptp_input.py's grammar requires an unquoted functor name to be a TPTP
# `lower_word` (LOWER token: `[a-z][A-Za-z0-9_]*`) — this is not a gavel
# quirk, it is the TPTP standard, so a name violating it is rejected by ANY
# conformant parser, this kit's own included, unless quoted. That means the
# raw text genuinely fails to PARSE (not merely fails some downstream
# validator) before we ever get an AST to inspect — the fix has to happen at
# the text level, on the ORIGINAL characters, before parsing.
#
# _find_invalid_names scans the text for a name-shaped run immediately followed by an
# argument list's "(" (i.e. a functor application). The two concrete shapes case 2 takes
# in practice are a stray parenthesised prefix glued to more identifier characters
# ("(2S)Flavan4One") and a run of letters/digits/commas/hyphens
# ("1,2-diacyl-sn-glycero-3-phosphocholine"). A run that already satisfies TPTP's
# lower_word rule is never touched: this only ever fires on a name that TPTP cannot
# read unquoted, never on an ordinary `steroid(x)`-style call.

_VALID_UNQUOTED = re.compile(r"^[a-z][A-Za-z0-9_]*$")

#: What the scan below steps over in one piece. A quoted atom and a comment hold no name to
#: quote; a ``$``-word is TPTP's own. A ``name`` is a run of the characters a chemical name is
#: made of, optionally with ONE parenthesised descriptor in front of it (``(2S)Flavan4One``):
#: after a closing parenthesis TPTP never continues with a letter or digit, so such a
#: parenthesis cannot be grouping.
_SCAN_RE = re.compile(r"""
    (?P<skip>'(?:\\.|[^'\\])*'|%[^\r\n]*|/\*.*?\*/)
  | (?P<own>\$\$?[A-Za-z0-9_]+)
  | (?P<name>(?:\([^()\s&|~!?=']{1,40}\)-?)?[A-Za-z0-9_](?:[A-Za-z0-9_,\-]*[A-Za-z0-9_\-])?)
  | (?P<bracket>[()\[\]])
  | (?P<other>.)
""", re.VERBOSE | re.DOTALL)

_ARGUMENTS_FOLLOW = re.compile(r"\s*\(")

#: A term that needs no quotes: a variable, a constant, a number.
_PLAIN_TERM = re.compile(r"[A-Za-z][A-Za-z0-9_]*|-?[0-9]+")

#: What stands in front of a comma INSIDE a chemical name: a locant (``1``, ``4a``, ``N``).
_LOCANT = re.compile(r"[0-9]+[A-Za-z]?|[A-Za-z]")


def _tptp_quote(name: str) -> str:
    """Wrap ``name`` in TPTP single quotes, escaping exactly ``\\`` and ``'``.

    The inverse of :func:`unicode_logic_kit.fol.tptp_input._functor_name`'s
    unescaping (``re.sub(r"\\\\(.)", r"\\1", s[1:-1])``): escaping only these
    two characters — backslash first, so a literal backslash in the name
    never gets swallowed by the quote-escaping step that follows — produces
    exactly the ``'(\\\\.|[^'\\\\])*'`` shape the grammar's ``SQ`` token
    requires, so the result always re-parses to ``name`` unchanged.
    """
    escaped = name.replace("\\", "\\\\").replace("'", "\\'")
    return f"'{escaped}'"


def _find_invalid_names(text: str):
    """Where ``text`` applies a name to arguments that TPTP does not allow unquoted.

    Returns ``(spans, ambiguous)``: the ``(start, end)`` of EVERY occurrence, in order, and
    the runs that may be one name or several arguments.

    A comma is what the two readings differ in. In front of an argument list of its own, at
    the level of the formula, ``1,2-diol(X)`` can only be one name. INSIDE an argument list a
    comma separates arguments, and the text in front of it is the reader's to take first:
    ``part(X,f(Y))`` has two arguments and nothing to quote, ``q(X,Foo(Y))`` has the second
    argument to quote and not ``X,Foo``. Where both readings exist (``p(1,2-diol(X))`` is
    ``p('1,2-diol'(X))`` or ``p(1,'2-diol'(X))``), or neither does, the run is reported as
    ambiguous and nothing is chosen.
    """
    spans, ambiguous = [], []
    levels = []                       # for each open bracket: is it an argument list?
    position = 0
    while position < len(text):
        match = _SCAN_RE.match(text, position)
        assert match is not None        # the last alternative takes any character
        position = match.end()
        if match.lastgroup == "bracket":
            if match.group() in "([":
                levels.append(False)
            elif levels:
                levels.pop()
            continue
        if match.lastgroup not in ("name", "own"):
            continue
        opening = _ARGUMENTS_FOLLOW.match(text, position)
        if opening is None:
            continue
        in_arguments = bool(levels and levels[-1])
        levels.append(True)
        position = opening.end()
        run = match.group()
        if match.lastgroup == "own":
            continue
        start = match.start()
        if in_arguments and "," in run and run[0] != "(":       # no term starts with "("
            *arguments, functor = run.split(",")
            if not all(_PLAIN_TERM.fullmatch(a) for a in arguments) or (
                    "-" in functor and all(_LOCANT.fullmatch(a) for a in arguments)):
                ambiguous.append(run)
                continue
            start, run = match.end() - len(functor), functor
        if not _VALID_UNQUOTED.match(run):
            spans.append((start, match.end()))
    return spans, ambiguous


def _quote_spans(text: str, spans) -> str:
    """``text`` with exactly the given spans quoted: the occurrences the scan found, never
    another place where the same characters stand (inside a longer name)."""
    pieces, cursor = [], 0
    for start, end in spans:
        pieces += [text[cursor:start], _tptp_quote(text[start:end])]
        cursor = end
    return "".join(pieces) + text[cursor:]


# ---------------------------------------------------------------------------
# Canonical renderer — full bracketing (case 1) + correct quoting (case 2)
# ---------------------------------------------------------------------------
#
# Node.to_tptp() (see _fol_nodes.py) already fully brackets every connective
# and quantifier UNCONDITIONALLY — that is exactly case 1's fix, for free.
# What it does NOT do is quote a name that needs quoting: it folds the first letter of a
# name, transliterates a constant to ASCII, and refuses what is then no TPTP word. A repair
# keeps every name as the text spells it, and quotes it. _render duplicates to_tptp()'s
# exact structural/operator choices (so behaviour is identical for everything that was
# already valid) and adds that.

def _uncap(name: str) -> str:
    """The TPTP spelling of a kit predicate whose spelling in a text is not known: the first
    letter lower-cased, the inverse of the reader's capitalising for a name that was written
    bare. (A formula that was READ has its spellings: see :func:`_render`.)"""
    return (name[:1].lower() + name[1:]) if name and name[0].isalpha() else name


def _render_name(name: str) -> str:
    """``name`` as a TPTP word: bare when TPTP allows it, else quoted, never changed."""
    return name if _VALID_UNQUOTED.match(name) else _tptp_quote(name)


def _render(node: Node, spellings: Mapping[str, str] = MappingProxyType({})) -> str:
    """Render ``node`` as canonical, gavel-compatible TPTP.

    Structurally identical to :meth:`Node.to_tptp` for every connective and quantifier (same
    brackets, same operators, same variable upper-casing). Names are written as they are and
    quoted when TPTP requires it; no name is ever transliterated, folded or otherwise
    replaced, so two names stay two names.

    ``spellings`` maps the kit name of a predicate to the name the text called it: the kit
    capitalises the first letter of a predicate, and ``foo`` and ``'Foo'`` are different TPTP
    words. For a formula that was read from a text this is the record of the reading
    (:meth:`~unicode_logic_kit.fol._source_symbols.SourceSymbols.spellings`), which holds
    every predicate of it; a predicate that is not in the map is written with a lower-case
    first letter.

    The truth constants ``$true`` and ``$false`` are TPTP's own propositions and are
    written as they are, never quoted: a quoted ``'$false'`` is an ordinary atom to
    Vampire, which then answers another question. A comparison or arithmetic symbol gets the
    word TPTP has for it at its number of arguments (``-`` is ``$difference`` of two and
    ``$uminus`` of one).

    Raises:
        NotImplementedError: a comparison or arithmetic symbol at a number of arguments TPTP
            has no word for, or a node outside the ``fof`` / ``cnf`` fragment.
    """
    if isinstance(node, Variable):
        return node.name.upper()
    if isinstance(node, Number):
        return _number_text(node.value)
    if isinstance(node, Constant):
        return _render_name(node.name)
    if isinstance(node, Function):
        name = (_tptp_word(TPTP_FUNCTION_WORDS, node.name, len(node.args))
                or _render_name(node.name))
        if not node.args:
            return name
        args = ",".join(_render(a, spellings) for a in node.args)
        return f"{name}({args})"
    if isinstance(node, Atom):
        truth = truth_constant_word(node)
        if truth is not None:
            return truth      # TPTP's own propositions: a quoted '$true' is an ordinary atom
        word = _tptp_word(TPTP_PREDICATE_WORDS, node.predicate, len(node.args))
        if word is not None and not word.startswith("$"):
            return f"({_render_infix(node, spellings)})"
        name = word or _render_name(spellings.get(node.predicate, _uncap(node.predicate)))
        if not node.args:
            return name
        args = ",".join(_render(a, spellings) for a in node.args)
        return f"{name}({args})"
    if isinstance(node, Not):
        return f"~({_render(node.formula, spellings)})"
    if isinstance(node, And):
        return f"({_render(node.left, spellings)} & {_render(node.right, spellings)})"
    if isinstance(node, Or):
        return f"({_render(node.left, spellings)} | {_render(node.right, spellings)})"
    if isinstance(node, Xor):
        return f"({_render(node.left, spellings)} <~> {_render(node.right, spellings)})"
    if isinstance(node, Implies):
        return f"({_render(node.left, spellings)} => {_render(node.right, spellings)})"
    if isinstance(node, Iff):
        return f"({_render(node.left, spellings)} <=> {_render(node.right, spellings)})"
    if isinstance(node, Quantifier):
        var = _render(node.variable, spellings)
        body = _render(node.formula, spellings)
        if node.type in ("forall", "∀"):
            return f"(![{var}]: {body})"
        if node.type in ("exists", "∃"):
            return f"(?[{var}]: {body})"
        raise ValueError(f"tptp_repair: unknown quantifier type {node.type!r}")
    raise NotImplementedError(
        f"tptp_repair: {type(node).__name__} is outside the fof/cnf fragment this module "
        "repairs (a typed quantifier '![X: sort]' belongs to a tff statement).")


def _render_infix(atom: Atom, spellings: Mapping[str, str]) -> str:
    left, right = (_render(a, spellings) for a in atom.args)
    return f"{left} {Atom.INFIX_PREDS_TPTP[atom.predicate]} {right}"


def _render_clause(node: Node, spellings: Mapping[str, str]) -> str:
    """Render the formula of a ``cnf`` statement: a FLAT disjunction of literals, which is
    all the grammar of a clause has (``cnf_formula ::= disjunction | (disjunction)``; E
    rejects ``((p | q) | r)`` inside ``cnf(...)``).

    Raises:
        NotImplementedError: ``node`` is no disjunction of literals, or holds what
            :func:`_render` refuses.
    """
    if isinstance(node, Or):
        return f"{_render_clause(node.left, spellings)} | {_render_clause(node.right, spellings)}"
    sign, atom = ("~", node.formula) if isinstance(node, Not) else ("", node)
    if not isinstance(atom, Atom):
        raise NotImplementedError(
            "tptp_repair: the formula of a cnf statement is a disjunction of literals (an "
            f"atom or a negated atom), and this one contains {type(atom).__name__}; write "
            "the statement as fof, or as several clauses.")
    if atom.predicate in Atom.INFIX_PREDS_TPTP and len(atom.args) == 2:
        return sign + _render_infix(atom, spellings)
    return sign + _render(atom, spellings)


_WS_RE = re.compile(r"\s+")


def _squash(text: str) -> str:
    """Whitespace-insensitive comparison key: TPTP tokens never depend on
    inter-token whitespace to disambiguate (unlike e.g. Python), so this is a
    safe basis for "is this really the same formula, modulo formatting"."""
    return _WS_RE.sub("", text)


# ---------------------------------------------------------------------------
# Case 3 — free variables: report, or (opt-in) close
# ---------------------------------------------------------------------------

def _drop_argument_fix(formula: Node, var: Variable) -> Optional[Node]:
    """Case 3's argument-drop fix: ``P(X) <=> …`` / ``P(X) => …`` becomes
    ``P <=> …`` when ``X`` is the SOLE free variable, is the entire (single)
    argument list of the left-hand definiendum, and does not recur on the
    right — i.e. exactly when the formula is, in substance, already a 0-ary
    molecule-level definition that only accidentally carries an argument.
    Returns ``None`` (defer to universal closure) whenever this precise shape
    does not hold — this function never guesses.
    """
    if not isinstance(formula, (Iff, Implies)):
        return None
    left = formula.left
    if not (isinstance(left, Atom) and len(left.args) == 1 and left.args[0] == var):
        return None
    if var in free_variables(formula.right):
        return None
    cls = type(formula)
    return cls(Atom(left.predicate, ()), formula.right)


def _close_universally(formula: Node, variables) -> Node:
    """Standard universal closure: wrap ``formula`` in ``∀v`` for every free
    ``v``, outermost quantifier first in alphabetical order (order among
    universal quantifiers never changes truth, so this is purely for
    deterministic, readable output)."""
    result = formula
    for var in sorted(variables, key=lambda v: v.name, reverse=True):
        result = Quantifier("∀", var, result)
    return result


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

class _NameRefusal(TptpParsingError):
    """The reader's refusal of a name of the text, told apart from a syntax error."""


def _failed(text: str, kind: str, message: str) -> RepairResult:
    return RepairResult(ok=False, formula=None, repaired_text=text,
                        issues=(Issue(kind, message),), changed=False)


def repair_tptp_formula(text: str, *, quote_invalid_names: bool = True,
                         close_free_variables: bool = False,
                         clause: bool = False) -> RepairResult:
    """Repair one bare TPTP FOF/CNF formula (no ``fof(...)`` wrapper).

    Pipeline:

    1. Try :func:`parse_tptp_formula` directly. If ``text`` fails to parse
       AND ``quote_invalid_names`` is true, look for case-2 candidates (see
       :func:`_find_invalid_names`) and retry on the quoted text. Neither
       candidate found nor the retry succeeding is honest failure:
       ``ok=False``, ``repaired_text`` left as the untouched input, a single
       ``"syntax_error"`` issue carrying the parser's own message. If the text (or
       the quoted text) has two names the AST could not keep apart
       (see the module docstring's ``"name_collision"``
       paragraph), that is honest failure too — ``ok=False`` rather than
       silently merging them. Whatever the reader or the renderer refuses is reported
       this way, a construct outside FOF/CNF (a typed quantifier) included; this function
       raises for no text.
    2. Free variables (case 3) are read off the resulting AST via
       :func:`~unicode_logic_kit.fol.nodes.free_variables`. Reported via a
       ``"free_variable"`` issue always; additionally CLOSED (via
       :func:`_drop_argument_fix` if that exact shape applies, else
       :func:`_close_universally`) only when ``close_free_variables=True``.
    3. ``repaired_text`` is :func:`_render` of the (possibly closed) AST —
       always fully bracketed (case 1, for free: ``Node.to_tptp`` already
       brackets unconditionally and :func:`_render` matches it exactly) and
       with every name that needs it quoted (case 2, render-time half: a
       name that arrived ALREADY quoted in ``text`` keeps its exact spelling,
       and its quotes where TPTP needs them).

    **Case-1 meaning-preservation argument** (why ``repaired_text``
    reparses to a formula structurally ``==`` the one parsed from ``text``,
    not just logically equivalent to it): the grammar's operator ladder is
    ``equiv > imp > disj > conj > unary`` (``<=>``/``<~>`` loosest, ``&``
    tightest among binary connectives), applied consistently whether or not
    the input carries redundant parentheses — parentheses only ever
    OVERRIDE precedence, they never change how already-unambiguous text
    parses. So ``p <=> a & b`` and ``p <=> (a & b)`` walk the identical
    production sequence (``equiv`` → two ``imp``s, the right one reducing
    through ``conj: conj "&" unary``) and build the identical tree,
    ``Iff(P, And(A, B))``, in either surface form. ``repaired_text`` is
    :func:`_render` of the AST parsed from ``text`` — by the identity above,
    reparsing it is guaranteed to retrace the same production sequence and
    rebuild the same tree, not merely an equivalent one. See
    ``test_bracket_normalisation_preserves_ast`` for the executable form of
    this argument (AST identity, plus an independent
    :func:`unicode_logic_kit.equivalent` check as a second witness).

    Args:
        text: a bare TPTP formula (as accepted by ``parse_tptp_formula``, or
            one violating unquoted-name syntax in the specific ways
            :func:`_find_invalid_names` targets).
        quote_invalid_names: attempt the case-2 raw-text quoting fallback
            when direct parsing fails. ``False`` disables ONLY this
            fallback attempt (unparseable input then reports ``ok=False``
            immediately) — it never suppresses the render-time quoting an
            already-parseable formula's own names may still need, since
            that is required for ``repaired_text`` to be valid TPTP at all.
        close_free_variables: apply case 3's fix (see step 2) instead of
            only reporting it. Default ``False``: report, never touch — an
            unclosed free variable never blocks ``ok=True``.
        clause: ``text`` is the formula of a ``cnf`` statement
            (:func:`repair_tptp_problem` passes the kind of the statement on). It is
            written as a flat disjunction of literals, a text that is none is reported
            ``ok=False``, and step 2 does not apply: the variables of a clause are
            universal as they stand.

    Returns:
        A :class:`RepairResult`.
    """
    issues = []
    working_text = text
    symbols = SourceSymbols("TPTP", _NameRefusal)
    try:
        formula = parse_tptp_formula(text, symbols=symbols)
    except _NameRefusal as exc:
        return _failed(text, "name_collision", str(exc))
    except (ParsingError, NotImplementedError) as exc:
        spans, ambiguous = _find_invalid_names(text) if quote_invalid_names else ((), ())
        if ambiguous:
            return _failed(
                text, "syntax_error",
                f"{ambiguous[0]!r} stands inside an argument list, where a comma separates "
                "arguments, and it can also be one name that contains a comma: quote the "
                "name that is meant, or put a space after a comma that separates.")
        if not spans:
            return _failed(text, "syntax_error", str(exc))
        names = list(dict.fromkeys(text[start:end] for start, end in spans))
        working_text = _quote_spans(text, spans)
        symbols = SourceSymbols("TPTP", _NameRefusal)
        try:
            formula = parse_tptp_formula(working_text, symbols=symbols)
        except _NameRefusal as exc2:
            return _failed(text, "name_collision", str(exc2))
        except (ParsingError, NotImplementedError) as exc2:
            return _failed(text, "syntax_error",
                           f"quoting {sorted(names)!r} did not make the formula parseable: {exc2}")
        for name in names:
            issues.append(Issue(
                "invalid_predicate_name",
                f"{name!r} is not a valid unquoted TPTP name "
                "(fails lower_word: [a-z][A-Za-z0-9_]*); single-quoted "
                "so the name is preserved exactly.",
                suggestion=_tptp_quote(name)))

    spellings = symbols.spellings()
    try:
        canonical_before_close = (
            _render_clause(formula, spellings) if clause else _render(formula, spellings))
    except NotImplementedError as exc:
        return _failed(text, "syntax_error", str(exc))
    if clause and _squash(working_text) == _squash(f"({canonical_before_close})"):
        canonical_before_close = f"({canonical_before_close})"     # the grammar has both forms
    if _squash(working_text) != _squash(canonical_before_close):
        issues.append(Issue(
            "bracket_normalisation",
            "brackets inside a clause removed: a cnf statement holds a flat disjunction."
            if clause else
            "the input parsed only via operator precedence; brackets made "
            "explicit (meaning-preserving — see repair_tptp_formula's "
            "docstring for the argument).",
            suggestion=canonical_before_close))
    if clause:
        # Read the flat text, whose disjunction nests to the left whatever the input did.
        return RepairResult(
            ok=True, formula=_universal_closure(parse_tptp_formula(canonical_before_close)),
            repaired_text=canonical_before_close, issues=tuple(issues),
            changed=_squash(text) != _squash(canonical_before_close))

    free = free_variables(formula)
    final_formula = formula
    if free:
        unbound = ", ".join(sorted(v.name for v in free))
        if close_free_variables:
            dropped = _drop_argument_fix(formula, next(iter(free))) if len(free) == 1 else None
            if dropped is not None:
                final_formula = dropped
                issues.append(Issue(
                    "free_variable",
                    f"unbound variable {unbound!r} is the sole argument of the "
                    "left-hand definiendum and does not recur on the right — "
                    "dropped it: the definition is, in substance, a 0-ary "
                    "property that only accidentally carries an argument.",
                    suggestion=_render(dropped, spellings)))
            else:
                final_formula = _close_universally(formula, free)
                issues.append(Issue(
                    "free_variable",
                    f"unbound variable(s) {unbound} closed via universal "
                    "quantification (standard universal-closure convention; "
                    "the argument-drop fix does not apply — the "
                    "formula is not a `predicate(X) <=> …`/`predicate(X) => …` "
                    "definition with X absent from the right-hand side).",
                    suggestion=_render(final_formula, spellings)))
        else:
            issues.append(Issue(
                "free_variable",
                f"unbound variable(s) {unbound} — not closed (default "
                "close_free_variables=False). The kit will not guess whether "
                "you meant universal closure or an argument that should be "
                "dropped; pass close_free_variables=True to apply the "
                "documented conservative fix, or rewrite by hand."))

    repaired_text = _render(final_formula, spellings)
    changed = _squash(text) != _squash(repaired_text)
    return RepairResult(ok=True, formula=final_formula, repaired_text=repaired_text,
                         issues=tuple(issues), changed=changed)


# ---------------------------------------------------------------------------
# Whole-problem repair
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _Statement:
    keyword: str
    name: str
    role: str
    formula_text: str
    formula_span: Tuple[int, int]


_QUOTED_ATOM = re.compile(r"'(?:\\.|[^'\\])*'", re.DOTALL)


def _skip_ws_and_comments(text: str, i: int) -> int:
    n = len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c == "%":
            while i < n and text[i] not in "\r\n":
                i += 1
        elif text[i:i + 2] == "/*":
            end = text.find("*/", i + 2)
            i = (end + 2) if end != -1 else n
        else:
            break
    return i


def _read_ident(text: str, i: int, what: str) -> Tuple[str, int]:
    n = len(text)
    start = i
    while i < n and (text[i].isalnum() or text[i] == "_"):
        i += 1
    if i == start:
        raise TptpRepairError(
            f"tptp_repair: expected {what} at position {start} in TPTP problem text")
    return text[start:i], i


def _read_statement_name(text: str, i: int) -> Tuple[str, int]:
    """The name of a statement: an identifier, an integer or a single-quoted atom (its text
    without the quotes, as the reader names it)."""
    quoted = _QUOTED_ATOM.match(text, i)
    if quoted is not None:
        return _functor_name(quoted.group()), quoted.end()
    return _read_ident(text, i, "statement name")


def _expect(text: str, i: int, ch: str, what: str) -> int:
    if i >= len(text) or text[i] != ch:
        raise TptpRepairError(
            f"tptp_repair: expected {ch!r} ({what}) at position {i} in TPTP problem text")
    return i + 1


def _depth_zero_stop(text: str, i: int, n: int, stop_at_comma: bool = False) -> int:
    """Index of the first ``)`` (or, with ``stop_at_comma``, ``,``) at bracket
    depth 0 from ``i``, skipping ``'...'`` atoms, ``"..."`` strings and
    comments; ``n`` if there is none. ``(`` and ``[`` both open a level."""
    depth = 0
    m = i
    while m < n:
        c = text[m]
        if c in ("'", '"'):
            m += 1
            while m < n and text[m] != c:
                m += 2 if text[m] == "\\" else 1
            m += 1
            continue
        if c == "%":
            while m < n and text[m] not in "\r\n":
                m += 1
            continue
        if text[m:m + 2] == "/*":
            end = text.find("*/", m + 2)
            m = (end + 2) if end != -1 else n
            continue
        if c in "([":
            depth += 1
        elif c in ")]":
            if depth == 0:
                return m if c == ")" else n
            depth -= 1
        elif c == "," and depth == 0 and stop_at_comma:
            return m
        m += 1
    return n


def _split_tptp_statements(text: str) -> Tuple[_Statement, ...]:
    """Locate every ``fof(name, role, FORMULA).`` / ``cnf(...)`` statement's
    exact ``FORMULA`` text span, without requiring the formula itself to be
    parseable — the whole point is to hand each formula to
    :func:`repair_tptp_formula` individually, so one broken statement must
    never prevent locating the others.

    A hand-rolled character scanner (not the Lark grammar) because the
    grammar's own ``file`` rule parses formulas inline: a syntax error in
    ANY one statement fails the whole file, which is exactly what per-formula
    repair needs to route around. Tracks ``'...'`` quoted atoms (backslash
    escapes) and ``%``/``/* */`` comments so parens/quotes inside them never
    perturb paren-depth tracking; a statement's formula ends at the first
    ``,`` or ``)`` seen at depth 0 (both ``()`` and ``[]`` count, so the comma
    in ``![X,Y]`` stays inside), and the statement at the ``)`` closing it,
    which must be followed (after whitespace/comments) by ``.``. Whatever sits
    between a formula's ``,`` and that ``)`` — the optional source and
    useful-info annotations — is left untouched. An ``include(...)``
    directive holds no formula and is skipped the same way.
    """
    n = len(text)
    i = 0
    out = []
    while True:
        i = _skip_ws_and_comments(text, i)
        if i >= n:
            break
        keyword, i = _read_ident(text, i, "'fof', 'cnf' or 'include'")
        if keyword == "include":
            i = _skip_ws_and_comments(text, i)
            i = _expect(text, i, "(", "include opening paren")
            end = _depth_zero_stop(text, i, n)
            if end >= n or text[end] != ")":
                raise TptpRepairError(
                    "tptp_repair: an include directive has unbalanced parentheses")
            after = _skip_ws_and_comments(text, end + 1)
            i = _expect(text, after, ".", "include terminator")
            continue
        if keyword not in ("fof", "cnf"):
            raise TptpRepairError(
                f"tptp_repair: unsupported TPTP statement keyword {keyword!r} "
                "(only fof, cnf and include are supported)")
        i = _skip_ws_and_comments(text, i)
        i = _expect(text, i, "(", "statement opening paren")
        i = _skip_ws_and_comments(text, i)
        name, i = _read_statement_name(text, i)
        i = _skip_ws_and_comments(text, i)
        i = _expect(text, i, ",", "name/role separator")
        i = _skip_ws_and_comments(text, i)
        role, i = _read_ident(text, i, "statement role")
        i = _skip_ws_and_comments(text, i)
        i = _expect(text, i, ",", "role/formula separator")
        i = _skip_ws_and_comments(text, i)
        formula_start = i

        m = _depth_zero_stop(text, i, n, stop_at_comma=True)
        if m >= n:
            raise TptpRepairError(
                f"tptp_repair: statement {name!r} has unbalanced parentheses "
                "(no closing ')' found for its formula)")
        formula_end = m
        if text[m] == ",":
            m = _depth_zero_stop(text, m + 1, n)
            if m >= n or text[m] != ")":
                raise TptpRepairError(
                    f"tptp_repair: statement {name!r} has unbalanced parentheses "
                    "(no closing ')' found after its annotations)")
        after = _skip_ws_and_comments(text, m + 1)
        after = _expect(text, after, ".", "statement terminator")

        out.append(_Statement(keyword=keyword, name=name, role=role,
                               formula_text=text[formula_start:formula_end],
                               formula_span=(formula_start, formula_end)))
        i = after
    return tuple(out)


@dataclass(frozen=True)
class ProblemRepairEntry:
    """One statement's repair, with its ``fof(...)`` name/role preserved."""

    name: str
    role: str
    result: RepairResult

    def to_dict(self) -> dict:
        return {"name": self.name, "role": self.role, "result": self.result.to_dict()}


@dataclass(frozen=True)
class ProblemRepairResult:
    """Whole-file repair: every statement's :class:`ProblemRepairEntry`, plus
    the reassembled file text (each statement's ``fof(``/``, name, role,``/
    ``).`` wrapper and every byte between statements — comments included —
    kept byte-for-byte; only each formula's own span is replaced by its
    ``RepairResult.repaired_text``, and only when that repair succeeded).
    """

    entries: Tuple[ProblemRepairEntry, ...]
    ok: bool
    repaired_text: str
    changed: bool

    def to_dict(self) -> dict:
        return {
            "entries": [e.to_dict() for e in self.entries],
            "ok": self.ok,
            "repaired_text": self.repaired_text,
            "changed": self.changed,
        }


def repair_tptp_problem(text: str, *, quote_invalid_names: bool = True,
                         close_free_variables: bool = False) -> ProblemRepairResult:
    """:func:`repair_tptp_formula`, applied statement-by-statement to a whole
    TPTP problem file (one or more ``fof(name, role, formula).`` /
    ``cnf(...)`` statements).

    Each statement is repaired independently (see :func:`_split_tptp_statements`
    for why a whole-file Lark parse cannot be used here: one broken formula
    must not block the rest), and only its formula span is rewritten in the
    reassembled ``repaired_text`` — the wrapper, name, role, and every
    comment/blank line survive untouched. ``ok`` is the conjunction of every
    per-statement ``RepairResult.ok``; ``changed`` the disjunction.

    A ``cnf`` statement stays one: its formula is repaired as a clause (see
    ``clause`` of :func:`repair_tptp_formula`). Two statements may use ``foo`` and
    ``'Foo'``: the text keeps both, each statement's ``formula`` holds its own, and
    :func:`~unicode_logic_kit.fol.tptp_input.parse_tptp` refuses to read the two
    statements as one problem.

    Raises:
        TptpRepairError: the file's statement STRUCTURE (not a formula's
            content) is malformed — an unrecognised keyword, a missing
            ``,``/``.``, or unbalanced parentheses that prevent even locating
            where a formula ends. Distinct from a per-formula syntax issue,
            which is reported per-entry instead.
    """
    statements = _split_tptp_statements(text)
    entries = []
    pieces = []
    cursor = 0
    all_ok = True
    any_changed = False
    for stmt in statements:
        result = repair_tptp_formula(
            stmt.formula_text, quote_invalid_names=quote_invalid_names,
            close_free_variables=close_free_variables, clause=stmt.keyword == "cnf")
        entries.append(ProblemRepairEntry(stmt.name, stmt.role, result))
        all_ok = all_ok and result.ok
        any_changed = any_changed or result.changed
        start, end = stmt.formula_span
        pieces.append(text[cursor:start])
        pieces.append(result.repaired_text)
        cursor = end
    pieces.append(text[cursor:])
    return ProblemRepairResult(entries=tuple(entries), ok=all_ok,
                                repaired_text="".join(pieces), changed=any_changed)
