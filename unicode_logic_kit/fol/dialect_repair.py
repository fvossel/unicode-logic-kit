"""Repair layer for LLM-generated formulas in the kit's OWN surface syntax.

Sibling of :mod:`unicode_logic_kit.fol.tptp_repair`, which repairs in TPTP the
three shapes LLM-generated formulas fail on for pure SYNTAX — worth repairing
rather than retrying, since a syntax rejection costs a whole generation
attempt. Carrying those three over to the kit's unicode dialect gives three
DIFFERENT answers, and which is which is this module's entire content:

1. **Biimplication structure error** — **does not exist here.** A strict
   TPTP parser (gavel, for one) rejects ``p(X) <=> a(X) & b(X)`` for lacking
   brackets around the right side. The kit's unicode grammar accepts it, and
   ``Node.to_unicode_str`` renders it back in exactly that form, so there is
   nothing to normalise in either direction. It is unambiguous because the
   grammar's ladder puts ``↔``/``→`` below ``∧``/``∨`` — and because the one
   shape that WOULD be ambiguous, mixing ``∧`` and ``∨`` at the same level,
   is refused outright rather than silently resolved by precedence.

   That refusal is why this module never inserts a bracket. ``A ∧ B ∨ C`` has
   two readings, they are different formulas, and picking one would throw
   away the exact property that makes this dialect worth generating in: the
   parser says "cannot mix" *before* a wrong reading reaches a model checker.
   Reported as a ``"mixed_connectives"`` issue with the grammar's own hint;
   never repaired.

2. **Invalid predicate name** — **repaired differently.** A chemical name
   used as a predicate (``1,2-diacyl-sn-glycero-3-phospho‐
   choline``, ``(2S)Flavan4One``) is not a legal token in any FOL surface
   syntax. TPTP has an escape hatch, single quoting, which preserves the
   name exactly; the unicode grammar quotes a CONSTANT (``'1,2-diacyl'`` as
   a term) but has no quoted form for a PREDICATE or a FUNCTION name
   (``'1,2-diacyl'(x)`` fails at the bracket after the closing quote), so the
   fix here is a sanitising RENAME through
   :class:`~unicode_logic_kit.fol.sanitize.NameMapping`. What stands between a
   pair of single quotes is a constant's name, exactly as written, and is
   never a candidate for this rename (see the limits below).

   Renaming such a name to a plain camelCase identifier is the obvious
   fallback, and it is a loss: the mapping back to the original chemical
   class name is gone. Here the mapping IS the return value (``names``, and
   the caller's own :class:`NameMapping`), so the original spelling is
   recoverable and the same original renames identically in every formula of
   a run when the caller passes one mapping through. Nothing is lost; it just
   lives beside the formula instead of inside it.

3. **Unbound variable error** — **repaired identically.** Free variables are
   read off the AST, which no longer knows what dialect it was written in, so
   this module calls tptp_repair's own two fixes
   (:func:`~unicode_logic_kit.fol.tptp_repair._drop_argument_fix`,
   :func:`~unicode_logic_kit.fol.tptp_repair._close_universally`) rather than
   reimplementing them — the two paths cannot drift apart if there is only
   one implementation.

4. **A truth glyph beside another dialect's connectives** — **repaired,
   and reported.** ``P -> ⊥`` is the Prover9 arrow with the unicode glyph for
   falsity, and no grammar reads it: the glyph is not ASCII, and the
   detection of the two ASCII-only dialects (Prover9, TPTP) keys on text that
   is ASCII, while the unicode ladder does not read ``->``. ``P -> Q`` parses
   (as Prover9) and ``P → ⊥`` parses (as the unicode ladder), so the mix is
   repaired the way ``P -> Q`` is: the glyphs ``⊤`` / ``⊥`` are read as the
   truth constants of the dialect the rest of the text is written in, first
   as Prover9's ``$T`` / ``$F``, then as TPTP's ``$true`` / ``$false``, and
   the first rewrite that parses wins. Either way the result holds the truth
   constants ``$true`` / ``$false``, and an ``"truth_glyph"`` issue says what
   was read as what. A rewrite that does not parse is discarded whole.

Public API: :func:`repair_formula`, returning a :class:`DialectRepairResult`
(a :class:`~unicode_logic_kit.fol.tptp_repair.RepairResult` plus the dialect
that parsed and the renamings applied), so a caller that already handles TPTP
repairs handles these with the same code.

Hard limits (refuse rather than silently reinterpret)
-------------------------------------------------------
* Mixed same-level connectives are reported, never bracketed (above).
* A rename is only ever attempted on text that FAILED to parse, and only for
  a name-shaped span in functor position that is legal in no symbol class —
  and it is kept only if the rewritten text then parses. A rewrite that does
  not make the input parseable is discarded whole: ``ok=False``, the original
  text returned untouched, and the parser's own farthest diagnosis reported.
* Every text between a pair of single quotes is left byte for byte as it was,
  in every step of this module (the scan for names, the rename, the reading of
  a truth glyph): a quoted constant such as ``'Foo-bar(x)'`` or ``'⊤'`` is a
  name, not a functor-position span and not a glyph. A pair is what the
  quoted-name terminal reads, and the escapes ``\\'`` and ``\\\\`` inside it
  do not end it; a quote without a partner is no pair and is left to the
  parser's message.
* The rename always picks the PREDICATE spelling (``[A-Z][a-zA-Z0-9]*``).
  A functor-position name is a predicate or a function depending only on its
  spelling, so this is a choice, not a reading — stated in the issue message
  each time. A case-2 name of this shape is a class predicate in practice; a
  name meant as a function symbol must be written legally by hand.
* A legalised name never collides with a symbol already in the text: the
  mapping's reserved set is preseeded with every identifier the text
  contains, so ``1,2-diacyl`` beside an existing ``P12diacyl`` yields
  ``P12diacyl2`` instead of merging the two predicates.
"""

import re
from dataclasses import dataclass
from functools import lru_cache
from typing import List, Optional, Tuple

from .nodes import Node, free_variables
# The three symbol-class patterns come from fol._identifiers — the SAME
# generated character classes the grammar itself lexes PREDICATE/NAME/
# VARIABLE with — rather than from sanitize.py. sanitize.py's patterns are a
# DIFFERENT, deliberately narrower thing: the strictly-ASCII subset safe to
# emit into TPTP/Prover9/SMT-LIB/Isabelle/CASL (see its module docstring), not
# "every name this dialect's parser accepts". Using sanitize's patterns here
# used to be harmless because they happened to coincide with the grammar's
# own (then-ASCII) terminals; once the grammar widened to Unicode letters,
# underscores, and digit-leading names, that coincidence broke — a legal name
# like `family_History` would fail sanitize's ASCII-only _NAME_RE and get
# needlessly (and destructively) renamed, even though it already parses fine.
# _is_legal_name has to ask what THIS dialect's grammar accepts, which is
# _identifiers, not what sanitize.py is willing to export.
from ._identifiers import (
    _UNSPELLABLE_CLASS,
    predicate_pattern as _predicate_pattern,
    name_pattern as _name_pattern,
    variable_pattern as _variable_pattern,
    uppercase_class as _uppercase_class,
    lowercase_class as _lowercase_class,
    combining_class as _combining_class,
)
from .sanitize import NameMapping
from .tptp_repair import (
    Issue, RepairResult, _close_universally, _drop_argument_fix, _squash,
)

__all__ = ["DialectRepairResult", "repair_formula"]


@dataclass(frozen=True)
class DialectRepairResult(RepairResult):
    """A :class:`~unicode_logic_kit.fol.tptp_repair.RepairResult` for
    :func:`repair_formula`.

    ``repaired_text`` is the kit's unicode rendering of the repaired AST
    (``Node.to_unicode_str``), not TPTP — it re-parses to ``formula``.

    ``dialect`` is what actually parsed (``parse_any``'s report), ``None``
    when nothing did. ``names`` lists the ``(original, legal)`` renamings
    case 2 applied, in application order — empty when nothing was renamed.
    The originals are recoverable from this alone; pass a shared
    :class:`~unicode_logic_kit.fol.sanitize.NameMapping` to
    :func:`repair_formula` to keep them consistent across a whole run.
    """

    dialect: Optional[str] = None
    names: Tuple[Tuple[str, str], ...] = ()

    def to_dict(self) -> dict:
        out = super().to_dict()
        out["dialect"] = self.dialect
        out["names"] = [{"original": o, "legal": l} for o, l in self.names]
        return out


# ---------------------------------------------------------------------------
# Quoted constants: what the scans below must not look into
# ---------------------------------------------------------------------------
#
# A constant may be written in single quotes, and the text between the quotes
# is its name exactly (``'1,2-diacyl'``, ``'Foo_bar(x)'``, ``'⊤'``). The scans
# of this module are regular expressions over raw text and know nothing of
# that, so each of them runs only on the stretches OUTSIDE the quoted spans.
#
# A quoted span is read the way the QUOTED_NAME terminal reads one — a quote,
# characters that are no quote, backslash or unspellable character, the escapes
# of a quote and of a backslash, a quote — with one deliberate widening: a
# backslash in front of ANY spellable character is taken as an escape. The
# grammar refuses ``'a\b'``, but a text that is being repaired may hold one, and
# its span still has to end at the quote the writer meant, not at the quote
# before it. The empty ``''`` is a span too (it has nothing to protect, and
# counting it keeps the quotes after it paired as the writer paired them).
# A quote with no partner is no span.
_QUOTED_SPAN = re.compile(
    rf"'(?:[^'\\{_UNSPELLABLE_CLASS}]|\\[^{_UNSPELLABLE_CLASS}])*'")


def _unquoted_stretches(text: str) -> List[str]:
    """The pieces of ``text`` between its quoted spans, in order.

    ``len(result)`` is one more than the number of spans; an empty piece stands
    where a span begins or ends the text. A piece never holds a quote that has a
    partner.
    """
    pieces: List[str] = []
    last = 0
    for span in _QUOTED_SPAN.finditer(text):
        pieces.append(text[last:span.start()])
        last = span.end()
    pieces.append(text[last:])
    return pieces


def _map_unquoted(text: str, rewrite) -> str:
    """``text`` with ``rewrite`` applied to each piece outside its quoted spans;
    every quoted span stays exactly as it was."""
    out: List[str] = []
    last = 0
    for span in _QUOTED_SPAN.finditer(text):
        out.append(rewrite(text[last:span.start()]))
        out.append(span.group(0))
        last = span.end()
    out.append(rewrite(text[last:]))
    return "".join(out)


# ---------------------------------------------------------------------------
# Case 2 — invalid names: raw-text detection
# ---------------------------------------------------------------------------
#
# A name-shaped span immediately before an argument list's "(", optionally
# preceded by one non-nested parenthesised fragment ("(2S)Flavan4One"). It is
# whole: what may stand in such a span is one set of characters (_name_in_functor_position),
# and none of them stands in front of it, so the span is never the tail of a longer name. The
# set holds the letters and digits of every script, because a name that a person or a model
# wrote is one name to them whatever the grammar thinks of its letters; the comma, the hyphen and
# the underscore, which chemical names and legal predicates hold; and the marks the
# grammar lets a letter carry. An underscore does not by itself make a name a case-2
# name (`Foo_bar(x)` reads as it is); a hyphen does (`Foo-bar(x)`).
#
# The scan that finds the names and the one that replaces them are this one expression, so
# a rename hits exactly the spans that were found.
@lru_cache(maxsize=1)
def _name_in_functor_position():
    """The compiled expression; group 1 is the name (see the comment above)."""
    # ``\w`` without λ, which is a binder of this dialect and never part of a name
    letter = "[^\\Wλ_]"
    part = f"(?:[^\\Wλ]|[,\\-{_combining_class()}])"
    return re.compile(
        rf"(?<!{part})(?<!\))((?:\([^()\n]{{1,40}}\))?{letter}{part}*)(?=\s*\()")


# The three symbol-class patterns (and the broader IDENT scan below) are
# built from fol._identifiers lazily, behind lru_cache, rather than at this
# module's import time: fol/__init__.py imports this module eagerly, so a
# module-level ``re.compile(_predicate_pattern())`` here would force
# _identifiers' once-per-process codepoint scan (~0.1-1s) onto every
# ``import unicode_logic_kit`` — even one that never calls repair_formula. The
# lru_cache still means the scan runs at most once per process; it just runs
# on first actual USE instead of on import.

@lru_cache(maxsize=1)
def _legal_name_patterns():
    return (
        re.compile(_predicate_pattern()),
        re.compile(_name_pattern()),
        re.compile(_variable_pattern()),
    )


@lru_cache(maxsize=1)
def _ident_re():
    """Every identifier-shaped span in the dialect's widened alphabet: a
    letter or digit, then letters/digits/underscores/combining marks — a
    superset of PREDICATE/NAME/VARIABLE/CONSTANT (permissive on purpose,
    since this only feeds the collision-avoidance preseed below, not a
    legality check)."""
    letters = f"{_uppercase_class()}{_lowercase_class()}"
    cont = f"{letters}0-9_{_combining_class()}"
    return re.compile(f"[{letters}0-9][{cont}]*")


#: Substring of a parse-error message that means the grammar refused a mix of
#: same-level connectives. Matching on the message text is the same small,
#: documented heuristic ``unicode_logic_kit.mcp.server._SPEC_HINTS`` already
#: uses to route a diagnosis; the hint itself is built in
#: ``unicode_logic_kit.fol.naming.mixing_info``.
_MIXING_MARKER = "cannot mix"


def _is_legal_name(name: str) -> bool:
    """Is ``name`` already a legal token in SOME symbol class of THIS
    dialect's grammar?

    Predicate, function/bare constant (NAME, including its underscored and
    digit-leading forms), or variable — see :mod:`unicode_logic_kit.fol.
    _identifiers` for the exact shapes. The variable class matters even
    though a variable is never a functor: ``∀x (…)`` puts ``x`` immediately
    before a "(" and so matches :func:`_name_in_functor_position` — renaming a bound
    variable to a predicate would destroy the formula, and the one thing
    keeping it out of the candidate list is that ``x`` is legal here.
    """
    pred_re, name_re, var_re = _legal_name_patterns()
    return bool(pred_re.fullmatch(name) or name_re.fullmatch(name)
                or var_re.fullmatch(name))


def _find_name_candidates(text: str) -> List[str]:
    """Distinct, order-preserving functor-position names in ``text`` that are
    legal in no symbol class. Nothing between a pair of single quotes is a
    candidate: that is a constant's name, not a name in functor position."""
    seen = set()
    out: List[str] = []
    for stretch in _unquoted_stretches(text):
        for match in _name_in_functor_position().finditer(stretch):
            name = match.group(1)
            if _is_legal_name(name) or name in seen:
                continue
            seen.add(name)
            out.append(name)
    return out


def _apply_renames(text: str, renames: Tuple[Tuple[str, str], ...]) -> str:
    """Replace every functor-position occurrence of each original name.

    By the expression that found the names (:func:`_name_in_functor_position`), so an occurrence is
    a whole name: one invalid name can end with another (``3-oxo-steroid`` and
    ``oxo-steroid``), or a legal name with an invalid one (``C3(x)`` and ``3(x)``), and
    neither is touched where the other is meant.

    Only the text outside single quotes is rewritten: the spelling of a quoted
    constant is the constant, so a quoted span that holds a candidate's
    spelling (``'1,2-diacyl(x)'``) stays as it is.
    """
    legal = dict(renames)
    return _map_unquoted(text, lambda stretch: _name_in_functor_position().sub(
        lambda match: legal.get(match.group(1), match.group(0)), stretch))


def _farthest(errors) -> str:
    """The most informative of ``parse_any``'s per-dialect messages.

    The FARTHEST failure, not the last listed — the dialects at the end of
    the detection order are the specialised ones that give up earliest on
    ordinary input. Same rule, same implementation, as
    :func:`unicode_logic_kit.api._suggest`'s.
    """
    from ..api import _message_progress  # deferred: api imports fol

    if not errors:
        return "no parser accepted the text"
    best = max(errors, key=lambda e: _message_progress(e.get("message", "")))
    return best.get("message", "")


def _failed(text: str, kind: str, message: str,
            suggestion: Optional[str] = None) -> DialectRepairResult:
    """An honest failure: nothing rewritten, the diagnosis handed back."""
    return DialectRepairResult(
        ok=False, formula=None, repaired_text=text,
        issues=(Issue(kind, message, suggestion=suggestion),), changed=False)


# ---------------------------------------------------------------------------
# Case 4 — a truth glyph beside another dialect's connectives
# ---------------------------------------------------------------------------

#: The unicode glyph of each truth constant and, for the two ASCII dialects, the
#: constant that dialect spells it with: ``(Prover9, TPTP)``.
_GLYPH_SPELLINGS = {"⊤": ("$T", "$true"), "⊥": ("$F", "$false")}
_GLYPH_RE = re.compile("[⊤⊥]")


def _glyph_rewrites(text: str):
    """The texts that spell each truth glyph of ``text`` as an ASCII dialect's own
    constant, Prover9's first and TPTP's second; nothing when ``text`` has no glyph.

    A glyph between single quotes is part of a constant's name (``'⊤'``) and is
    neither found nor rewritten."""
    if not any(_GLYPH_RE.search(stretch) for stretch in _unquoted_stretches(text)):
        return
    for column in (0, 1):
        yield _map_unquoted(
            text,
            lambda stretch, column=column: _GLYPH_RE.sub(
                lambda m: _GLYPH_SPELLINGS[m.group(0)][column], stretch)), column


def _parse_reading_glyphs(text: str, dialect: Optional[str]):
    """``(parse result, rewritten text)``: ``text`` parsed as it stands, else, when it
    does not parse and holds a truth glyph, parsed with the glyphs spelled as an ASCII
    dialect's constants (see the module docstring, case 4). The rewritten text is
    ``None`` when the text parsed as it stands or no rewrite parsed."""
    from ..api import parse_any  # deferred: api imports fol

    parsed = parse_any(text, hint=dialect)
    if parsed.ok:
        return parsed, None
    for rewritten, _column in _glyph_rewrites(text):
        retried = parse_any(rewritten, hint=dialect)
        if retried.ok:
            return retried, rewritten
    return parsed, None


def _glyph_issue(rewritten: str, dialect_name: Optional[str]) -> Issue:
    return Issue(
        "truth_glyph",
        "the text writes the truth glyph ⊤ / ⊥ beside the connectives of another "
        f"dialect, which no single grammar reads; the glyphs were read as that "
        f"dialect's own truth constants ({rewritten!r}), and the formula parsed "
        f"as {dialect_name!r}. The result holds the truth constants $true / $false.",
        suggestion=rewritten)


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

def repair_formula(text: str, *, dialect: Optional[str] = None,
                   sanitize_invalid_names: bool = True,
                   close_free_variables: bool = False,
                   mapping: Optional[NameMapping] = None
                   ) -> DialectRepairResult:
    """Repair one formula written in the kit's own surface syntax.

    Pipeline:

    1. Parse via :func:`unicode_logic_kit.api.parse_any`. A text that does not
       parse but holds the truth glyph ``⊤`` / ``⊥`` beside another dialect's
       connectives (``P -> ⊥``) is read with the glyph spelled as that
       dialect's constant (case 4), and says so in an issue. On failure, if the
       grammar refused a mix of same-level connectives, report it and stop
       (case 1' — never bracketed, see the module docstring). Otherwise, if
       ``sanitize_invalid_names``, rename every functor-position name that is
       legal in no symbol class (case 2) and re-parse; a rewrite that still
       does not parse is discarded entirely.
    2. Free variables (case 3) are read off the AST: always reported, and
       additionally closed — argument-drop where that exact shape holds, else
       universal closure — only when ``close_free_variables=True``.
    3. ``repaired_text`` is the unicode rendering of the resulting AST.

    Args:
        text: one formula in the kit's unicode syntax.
        dialect: pin the dialect (``parse_any``'s ``hint``) instead of
            detecting it. ``"unicode"`` for the whole mode ladder, a mode
            name (``"fol"``, ``"modal"``, …) for one mode.
        sanitize_invalid_names: attempt case 2's rename when parsing fails.
            ``False`` reports the syntax error unchanged.
        close_free_variables: apply case 3's fix instead of only reporting
            it. Default ``False``: report, never touch — an unclosed free
            variable never blocks ``ok=True``, because the AST is valid; the
            kit just will not guess whether you meant universal closure or an
            argument that should be dropped.
        mapping: an existing :class:`NameMapping` to extend, so the same
            original name renames to the same token across a whole run. A
            fresh one is used when omitted.

    Returns:
        A :class:`DialectRepairResult`.
    """
    issues: List[Issue] = []
    renames: Tuple[Tuple[str, str], ...] = ()

    parsed, glyph_text = _parse_reading_glyphs(text, dialect)
    if glyph_text is not None:
        issues.append(_glyph_issue(glyph_text, parsed.dialect))
    if not parsed.ok:
        message = _farthest(parsed.errors)
        if _MIXING_MARKER in message.lower():
            return _failed(
                text, "mixed_connectives",
                f"{message} The kit does not bracket this for you: the two "
                "readings are different formulas and choosing one would be a "
                "guess. Write the brackets you mean.")
        if not sanitize_invalid_names:
            return _failed(text, "syntax_error", message)

        candidates = _find_name_candidates(text)
        if not candidates:
            return _failed(text, "syntax_error", message)

        if mapping is None:
            mapping = NameMapping()
        # Preseed with the identifiers already in the text so a legalised
        # name can never collide with a symbol that is already there (see
        # the module docstring's collision limit). The words of a quoted
        # constant are in the preseed too, on purpose: that reads the text and
        # rewrites nothing, and a legal name that a constant already spells is
        # one more name to keep the renamed predicate away from.
        mapping.used.update(match.group(0) for match in _ident_re().finditer(text))
        renames = tuple((name, mapping.for_predicate(name)) for name in candidates)
        # A mapping that comes from an earlier formula has given its tokens already, without
        # knowing the names of this text.
        taken = {match.group(0) for stretch in _unquoted_stretches(text)
                 for match in _ident_re().finditer(stretch)} - set(candidates)
        for name, legal in renames:
            if legal in taken:
                return _failed(
                    text, "invalid_predicate_name",
                    f"{name!r} is renamed to {legal!r} by the mapping that was passed in, and this "
                    f"text has a {legal!r} of its own: one name would stand for two predicates. "
                    f"Rename one of them, or repair this formula with a fresh mapping.")

        retried = _apply_renames(text, renames)
        parsed, glyph_text = _parse_reading_glyphs(retried, dialect)
        if glyph_text is not None:
            issues.append(_glyph_issue(glyph_text, parsed.dialect))
        if not parsed.ok:
            names = sorted(name for name, _legal in renames)
            return _failed(
                text, "syntax_error",
                f"renaming {names!r} did not make the formula parseable: "
                f"{_farthest(parsed.errors)}")
        for name, legal in renames:
            issues.append(Issue(
                "invalid_predicate_name",
                f"{name!r} is a legal token in no symbol class of this "
                f"dialect; renamed to the predicate {legal!r}. The original "
                "spelling is preserved in this result's `names` (and in the "
                "NameMapping, if you passed one) — nothing about the name is "
                "lost, but it now lives beside the formula rather than in it.",
                suggestion=legal))

    formula: Node = parsed.formula
    final_formula = formula
    free = free_variables(formula)
    if free:
        names_text = ", ".join(sorted(v.name for v in free))
        if close_free_variables:
            dropped = (_drop_argument_fix(formula, next(iter(free)))
                       if len(free) == 1 else None)
            if dropped is not None:
                final_formula = dropped
                issues.append(Issue(
                    "free_variable",
                    f"unbound variable {names_text!r} is the sole argument of "
                    "the left-hand definiendum and does not recur on the "
                    "right — dropped it: the definition is, in substance, a "
                    "0-ary property that only accidentally carries an "
                    "argument.",
                    suggestion=dropped.to_unicode_str()))
            else:
                final_formula = _close_universally(formula, free)
                issues.append(Issue(
                    "free_variable",
                    f"unbound variable(s) {names_text} closed via universal "
                    "quantification (standard universal-closure convention; "
                    "the argument-drop fix does not apply — the formula is "
                    "not a `P(x) ↔ …`/`P(x) → …` definition with x absent "
                    "from the right-hand side).",
                    suggestion=final_formula.to_unicode_str()))
        else:
            issues.append(Issue(
                "free_variable",
                f"unbound variable(s) {names_text} — not closed (default "
                "close_free_variables=False). The kit will not guess whether "
                "you meant universal closure or an argument that should be "
                "dropped; pass close_free_variables=True to apply the "
                "documented conservative fix, or rewrite by hand."))

    repaired_text = final_formula.to_unicode_str()
    return DialectRepairResult(
        ok=True, formula=final_formula, repaired_text=repaired_text,
        issues=tuple(issues),
        changed=_squash(text) != _squash(repaired_text),
        dialect=parsed.dialect, names=renames)
