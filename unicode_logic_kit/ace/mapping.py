"""ACE-DRS → kit DRS: the pure fragment, with a per-condition verdict.

The reader (:mod:`unicode_logic_kit.ace.drs_reader`) delivers APE's DRS
verbatim; this module decides, condition by condition, what the kit's
classical DRS core (:mod:`unicode_logic_kit.drt.nodes`: ``Pred``/``Eq``/
``Neg``/``Impl``/``Or``) can carry — and REFUSES the rest by name, with a
reason and the milestone that will change the verdict. A sentence maps
either completely or not at all: there is no partial DRS with conditions
silently dropped, because a DRS missing one condition of the original does
not mean "most of" the original — it means something else.

Vocabulary — what a mapped condition becomes
--------------------------------------------
Nouns, verbs, adjectives, adverbs and prepositions become kit predicates,
uppercased into the kit convention. Events stay, neo-Davidsonian::

    object(A,man,countable,na,eq,1)   ->  Man(x1)
    predicate(B,see,A,C)              ->  See(e1, x1, x2)
    modifier_pp(B,in,G)               ->  In(e1, x3)
    modifier_adv(B,loudly,pos)        ->  Loudly(e1)
    property(A,rich,pos)              ->  Rich(x1)
    property(A,tall,comp_than,B)      ->  Tall_comp_than(x1, x2)
    relation(A,of,B)                  ->  Of(x1, x2)
    has_part(G,named('John'))         ->  Part_of(john, g1)
    object(G,na,countable,na,eq,2)    ->  Card(g1, =, 2)
    object(G,man,countable,na,geq,3)  ->  Card(g1, >=, 3),
                                          [x2 | Part_of(x2, g1)] => [ | Man(x2)]
    object(A,somebody,countable,na,eq,1)  ->  no condition
    object(A,something,dom,na,na,na)      ->  no condition

The indefinite pronouns (somebody, everybody, nobody, something, …) are
quantifiers without a noun: APE prints ``somebody``/``something`` in the noun's
place, and Attempto's TPTP writes ``$true`` for it. So "Everybody waits." is
``[ | [x1 | ] => [e1 | Wait(e1, x1)]]``, and says it of John.

Every argument reaches the target or stops the mapping: a measurement unit
("3 kg of apples" is no group of 3 apples) is refused by name.

One word can be two symbols: "There is a human X. X is not human." has the noun
``human`` and the adjective ``human``, which APE keeps apart and which say
different things. A kit predicate name therefore belongs to one word in one
part of speech. When two of a text would get the same name, the first in the
order ``of``, noun, verb, adjective, adverb, preposition keeps it and the other
is named after its part of speech (``Human_adjective``);
:attr:`DrsMapping.predicates` returns the table.

Since 0.24.0 the plural shapes land on the DRS core's ``Card``/``Part``
conditions: a coordination group contributes its cardinality, a counted
plural additionally distributes its noun over the members via a membership
duplex — while the group referent itself stays a term for the verb, which
is ACE's COLLECTIVE reading of the unmarked plural ("at least 3 men wait"
asserts a waiting group of >= 3 men, not three individual waits; "each of"
compiles to the duplex and distributes, exactly as APE hands it over).

A non-``pos`` degree is folded into the predicate NAME (``Tall_comp_than``)
rather than dropped — no morphology is attempted ("taller" is never
reconstructed from ``tall``), and the underscore forms are legal kit
predicates since 0.23.1. The copula follows Attempto's own reference
translation, measured on its TPTP output: ``predicate(B,be,X,Y)`` becomes
the EQUALITY ``X = Y`` and the be-event referent is dropped — but only when
that referent occurs nowhere else in the whole DRS; if something modifies
the be-event (nothing in the measured corpus does), the guard keeps it as a
``Be(e, x, y)`` predicate instead of silently orphaning the modifier.

Referents are renamed to the kit's convention by ROLE, in order of
declaration: events (first argument of a ``predicate`` condition) become
``e1, e2, …``, group referents (a ``na``-noun ``object`` or the whole of a
``has_part``) become ``g1, …``, everything else ``x1, …``. Proper names
become kit constants (``named('John')`` → ``john``); values become ``c_``
constants (``int(30)`` → ``c_30``, ``string('Johnny')`` → ``c_Johnny``) —
each table is deterministic, collision-checked, and returned on the result.
A referent of a left disjunct that the right one mentions ("A man waits or he
sleeps.") is declared by the box around the disjunction, which is where a
classical DRS can see it from both sides
(:func:`~unicode_logic_kit.ace.drs_reader.hoist_shared_referents`).

What is refused, and where it goes
-----------------------------------
- **modal boxes** — no modal conditions in a classical DRS → ACE-3, done:
  use :func:`unicode_logic_kit.ace.translate.ace_to_formula`;
- **question / query** — a question is not an assertion → likewise
  ``ace_to_formula``;
- **command** — no imperative semantics decided (no milestone: undecided);
- **~ (negation as failure)** — not classical negation (no milestone);
- **the [...] list condition** — the maximality reading of ``exactly``/``at
  most`` is a counting quantifier over a compound scope, a FORMULA-level
  construct → ``ace_to_formula`` carries it (the distributive counting
  reading, documented there);
- **formula / expr** — arithmetic terms have no place in a DRS condition's
  referent/constant arguments → ``ace_to_formula`` carries it.

Everything else unseen (a functor or arity outside the measured corpus)
is refused as exactly that — "not in the measured corpus" — rather than
guessed at.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Optional, Tuple, Union

from ..drt.nodes import DRS, Condition, Eq, Impl, Neg, Or, Pred, is_constant_name
from ..fol._fol_nodes import _number_text, numeral_key
from .drs_reader import (
    AceAtom, AceCommand, AceCondition, AceCondList, AceDrs, AceExpr, AceImpl,
    AceInt, AceModal, AceNaf, AceNamed, AceNeg, AceOr, AceQuestion, AceReal,
    AceString, AceTerm, AceTermApp, AceVar, _QUOTED, hoist_shared_referents,
    parse_ape_drs,
)
from .runner import AceError, AceParseError, run_ape

__all__ = [
    "map_ace_drs", "ace_to_drs", "DrsMapping", "ConditionReport",
    "condition_statistics", "AceUnsupportedError",
]


class AceUnsupportedError(AceError):
    """The text is ACE, but at least one of its DRS conditions is outside
    what the requested route can carry. ``rows`` holds the FULL per-condition
    report — the unsupported entries name the reason and, where one exists,
    the milestone that will change the verdict."""

    def __init__(self, message: str, rows: Tuple["ConditionReport", ...]):
        super().__init__(message)
        self.rows = rows

    @property
    def unsupported(self) -> Tuple["ConditionReport", ...]:
        return tuple(r for r in self.rows if r.verdict == "unsupported")


@dataclass(frozen=True)
class ConditionReport:
    """One condition's verdict. ``condition`` is APE's own rendering (the
    sub-boxes of a complex condition elided to ``…`` — their conditions get
    rows of their own), ``target`` the kit rendering when mapped (``(none)``
    for an indefinite pronoun, which adds no condition),
    ``reason``/``milestone`` the refusal when not. ``sentence``/``token``
    point back into the ACE text for atomic conditions; complex shells and
    implicit conditions carry ``None``."""

    condition: str
    verdict: str  # "mapped" | "unsupported"
    target: str = ""
    reason: str = ""
    milestone: str = ""
    sentence: Optional[int] = None
    token: Optional[int] = None


@dataclass(frozen=True)
class DrsMapping:
    """The result of :func:`map_ace_drs`.

    ``drs`` is the kit DRS when EVERY condition mapped (``complete``), else
    ``None`` — never a partial structure. ``rows`` is the per-condition
    report either way. ``referents``, ``constants`` and ``predicates`` are the
    renaming tables (APE's name / the source term's rendering / the part of
    speech, word and degree → kit name), returned
    so a caller can trace any kit symbol back to its origin."""

    drs: Optional[DRS]
    rows: Tuple[ConditionReport, ...]
    referents: Dict[str, str]
    constants: Dict[str, str]
    predicates: Dict[Tuple[str, str, str], str] = field(default_factory=dict)

    @property
    def complete(self) -> bool:
        return self.drs is not None

    @property
    def unsupported(self) -> Tuple[ConditionReport, ...]:
        return tuple(r for r in self.rows if r.verdict == "unsupported")


def condition_statistics(mappings) -> Dict[Tuple[str, str, str], int]:
    """Aggregate report rows over many mappings — the ACE-5 data basis.

    Keys are ``(condition label, verdict, milestone)``; the label is the
    functor with arity for atoms (``object/6``) and the bare functor for
    complex shells. Feed it ``map_ace_drs`` results over a corpus and the
    counts say exactly which core extension pays for how many sentences.
    """
    counts: Dict[Tuple[str, str, str], int] = {}
    for mapping in mappings:
        for row in mapping.rows:
            key = (_row_label(row), row.verdict, row.milestone)
            counts[key] = counts.get(key, 0) + 1
    return counts


def _row_label(row: ConditionReport) -> str:
    # Strip the -S/T index an atomic render carries before reading the
    # arity off the argument list; a quoted name counts as one word, whatever
    # commas and brackets it holds.
    body = re.sub(r"-[0-9]+/(?:[0-9]+|'')$", "", row.condition)
    body = re.sub(_QUOTED, "q", body, flags=re.DOTALL)
    head = body.split("(", 1)[0]
    if "…" in body or not body.endswith(")"):
        return head or body
    inner = body[len(head) + 1:-1]
    depth = 0
    arity = 1 if inner else 0
    for ch in inner:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif ch == "," and depth == 0:
            arity += 1
    return f"{head}/{arity}"


# ---------------------------------------------------------------------------
# Renaming
# ---------------------------------------------------------------------------

_ALNUM = re.compile(r"[^a-zA-Z0-9]+")


def _named_constant(name: str) -> str:
    """The proper-name rule, shared with the differential's alignment side:
    ``John`` → ``john``; a name whose lowercase form is no bare constant of the
    kit (``E1`` is a referent, ``5th`` starts with a digit) takes the explicit
    ``c_`` form instead."""
    base = _ALNUM.sub("", name) or "name"
    lowered = base[0].lower() + base[1:]
    return lowered if is_constant_name(lowered) else "c_" + base


def _number_constant(value: Union[int, float]) -> str:
    """The constant that stands for a number where only constants can stand:
    ``30`` → ``c_30``, ``-1.5`` → ``c_m1p5``, ``0.00001`` → ``c_0p00001``. One name
    per value, so ``2`` and ``2.0`` are both ``c_2``."""
    if numeral_key(value).lstrip("-").isdigit():
        value = int(value)
    sign = "m" if value < 0 else ""
    return "c_" + sign + _number_text(abs(value)).replace(".", "p")


#: A predicate symbol of APE: part of speech, word, degree (``pos`` where there is none).
_Symbol = Tuple[str, str, str]

#: APE's functors that carry a word, with the part of speech, the numbers of arguments the
#: corpus has, and the position of the degree.
_WORD_CONDITIONS: Dict[str, Tuple[str, Tuple[int, ...], Optional[int]]] = {
    "relation": ("relation", (3,), None),
    "object": ("noun", (6,), None),
    "predicate": ("verb", (3, 4, 5), None),
    "property": ("adjective", (3, 4), 2),
    "modifier_adv": ("adverb", (3,), 2),
    "modifier_pp": ("preposition", (3,), None),
}
_PARTS_OF_SPEECH = tuple(part for part, _arities, _degree in _WORD_CONDITIONS.values())

#: What APE prints in the noun's place for somebody/everybody/nobody and something/….
_INDEFINITE_PRONOUNS = ("somebody", "something")


def _is_coordination(cond: AceAtom) -> bool:
    """True iff ``cond`` is the group of a coordination ("John and Mary"), which has no noun.

    APE writes ``na`` in the noun's place and gives the condition no token of the text. An
    ``object`` condition that has a token stands for a word, also when that word's symbol is
    ``na`` (sodium, in a user lexicon).
    """
    return (cond.functor == "object" and len(cond.args) == 6 and cond.args[1] == "na"
            and cond.token is None)


def _symbol_of(cond: AceAtom) -> Optional[_Symbol]:
    """The predicate symbol ``cond`` applies, or None if it applies none (or is unknown)."""
    if cond.functor not in _WORD_CONDITIONS or _is_coordination(cond):
        return None
    part, arities, degree_at = _WORD_CONDITIONS[cond.functor]
    if len(cond.args) not in arities:
        return None
    word = cond.args[1]
    degree = "pos" if degree_at is None else cond.args[degree_at]
    if (not isinstance(word, str) or not isinstance(degree, str)
            or (part == "noun" and word in _INDEFINITE_PRONOUNS)):
        return None
    return part, word, degree


def _predicate_names(symbols: Iterable[_Symbol]) -> Dict[_Symbol, str]:
    """A kit predicate name for every symbol, two symbols never sharing one.

    The names depend on the SET of symbols only, not on the order in which a text (or
    another rendering of the same text) mentions them. ``Part_of`` is the membership
    condition's and no word gets it.
    """
    names: Dict[_Symbol, str] = {}
    taken = {"Part_of"}
    for symbol in sorted(set(symbols), key=lambda s: (_PARTS_OF_SPEECH.index(s[0]), s)):
        part, word, degree = symbol
        base = candidate = _degree_name(word, degree)
        n = 1
        while candidate in taken:
            candidate = f"{base}_{part}" + (f"_{n}" if n > 1 else "")
            n += 1
        taken.add(candidate)
        names[symbol] = candidate
    return names


class _Renamer:
    """Deterministic APE-name → kit-name tables for referents and constants.

    Role detection is a PRE-pass over the whole tree (an event referent is
    one that appears as the first argument of any ``predicate`` condition;
    a group referent as the ``na``-noun of an ``object`` or the whole of a
    ``has_part``), so a referent's kit name never depends on which condition
    happens to be visited first.
    """

    def __init__(self, root: AceDrs):
        #: the be-events an equality replaces (see :func:`_be_events_to_drop`)
        self.dropped = _be_events_to_drop(root)
        events, groups, symbols = set(), set(), set()
        for cond in root.walk_conditions():
            if not isinstance(cond, AceAtom):
                continue
            symbol = _symbol_of(cond)
            if symbol is not None and not (cond.functor == "predicate"
                                           and isinstance(cond.args[0], AceVar)
                                           and cond.args[0].name in self.dropped):
                symbols.add(symbol)
            if cond.functor == "predicate" and cond.args and isinstance(
                    cond.args[0], AceVar):
                events.add(cond.args[0].name)
            if (cond.functor == "object" and len(cond.args) == 6
                    and isinstance(cond.args[0], AceVar)):
                _ref, _noun, cls, _unit, op, count = cond.args
                # A coordination group (na-noun) or a counted plural — both
                # denote GROUPS, so both take g-names for traceability.
                if _is_coordination(cond) or (op in _ACE_OPS and cls != "mass"
                                              and not (op == "eq" and count == 1)):
                    groups.add(cond.args[0].name)
            if (cond.functor == "has_part" and cond.args
                    and isinstance(cond.args[0], AceVar)):
                groups.add(cond.args[0].name)
        self._events, self._groups = events, groups
        self.referents: Dict[str, str] = {}
        self.constants: Dict[str, str] = {}
        self.predicates = _predicate_names(symbols)
        #: kit constant -> the number it stands for, for the formula route
        self.numbers: Dict[str, Union[int, float]] = {}
        self._counters = {"e": 0, "g": 0, "x": 0}
        for box in root.walk_boxes():
            for ref in box.referents:
                self._assign(ref.name)

    def _assign(self, ape_name: str) -> None:
        if ape_name in self.referents:
            return
        prefix = ("e" if ape_name in self._events
                  else "g" if ape_name in self._groups else "x")
        self._counters[prefix] += 1
        self.referents[ape_name] = f"{prefix}{self._counters[prefix]}"

    def fresh(self, prefix: str = "x") -> str:
        """A synthetic referent no APE variable maps to — the member variable
        of a plural object's membership duplex, or a counting variable. Uses
        the same per-prefix counters as :meth:`_assign`, so synthetic and
        mapped names share one numbering and cannot collide."""
        self._counters[prefix] = self._counters.get(prefix, 0) + 1
        name = f"{prefix}{self._counters[prefix]}"
        while name in self.referents.values():
            self._counters[prefix] += 1
            name = f"{prefix}{self._counters[prefix]}"
        return name

    def referent(self, var: AceVar) -> str:
        if var.name not in self.referents:
            # A variable used but never declared would be an APE invariant
            # violation; name it visibly rather than crashing.
            self._assign(var.name)
        return self.referents[var.name]

    def constant(self, term: Union[AceNamed, AceInt, AceReal, AceString]) -> str:
        key = term.render()
        if key in self.constants:
            return self.constants[key]
        number: Optional[Union[int, float]] = None
        if isinstance(term, AceNamed):
            base = _named_constant(term.name)
        elif isinstance(term, AceString):
            base = _string_constant(term.value)
        else:
            number = term.value
            for name, value in self.numbers.items():
                if value == number:             # int(2) and real(2.0)
                    self.constants[key] = name
                    return name
            base = _number_constant(number)
        candidate, n = base, 1
        while candidate in self.constants.values():
            n += 1
            candidate = f"{base}{n}" if not base.startswith("c_") \
                else f"{base}x{n}"
        self.constants[key] = candidate
        if number is not None:
            self.numbers[candidate] = number
        return candidate


#: APE's cardinality operators in kit spelling (drt.CARD_OPS). ``na`` never
#: reaches this table (mass nouns are handled before it).
_ACE_OPS = {"eq": "=", "geq": ">=", "leq": "<=", "exactly": "=",
            "greater": ">", "less": "<"}


def _kit_predicate(name: str) -> str:
    """``man`` → ``Man``; anything non-alphanumeric becomes ``_`` (legal in
    kit predicates since 0.23.1, e.g. the chem vocabulary's Has_bond_to), and a
    name that does not start with a letter gets a ``P`` in front (``5-ring`` →
    ``P5_ring``): the result is a legal predicate name for every word."""
    cleaned = re.sub(r"[^a-zA-Z0-9_]+", "_", name).strip("_")
    if not cleaned[:1].isalpha():
        cleaned = "P" + cleaned
    return cleaned[0].upper() + cleaned[1:]


def _string_constant(value: str) -> str:
    """The constant of a quoted string: ``Johnny`` → ``c_Johnny``."""
    return "c_" + (_ALNUM.sub("", value) or "str")


def _degree_name(base: str, degree: str) -> str:
    return _kit_predicate(base) if degree == "pos" \
        else _kit_predicate(f"{base}_{degree}")


# ---------------------------------------------------------------------------
# Atomic-condition mapping (shared with the ACE-3 formula route)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _Unsupported:
    reason: str
    milestone: str = ""


# What an atomic condition says. The shapes carry STRINGS (kit referent, constant and predicate
# names), so both consumers — drt conditions here, fol atoms in .translate — build their own nodes.

@dataclass(frozen=True)
class _Nothing:
    """An indefinite pronoun: its referent is declared, nothing is said of it."""


@dataclass(frozen=True)
class _Applied:
    """``predicate(args)``."""

    predicate: str
    args: Tuple[str, ...]


@dataclass(frozen=True)
class _Equal:
    """``left = right``."""

    left: str
    right: str


@dataclass(frozen=True)
class _Size:
    """``|group| op number``, ``op`` spelled as the kit's ``Card`` spells it."""

    group: str
    op: str
    number: int


@dataclass(frozen=True)
class _CountedNoun:
    """``size``, and ``predicate`` is true of every member of the group."""

    size: _Size
    predicate: str


@dataclass(frozen=True)
class _Member:
    """``member`` is a part of ``group``."""

    member: str
    group: str


_Mapped = Union[_Nothing, _Applied, _Equal, _Size, _CountedNoun, _Member, _Unsupported]


@dataclass(frozen=True)
class _Object:
    """The arguments of an ``object/6`` condition the kit can carry."""

    referent: AceVar
    noun: str
    cls: AceTerm
    op: AceTerm
    count: AceTerm

    @property
    def size(self) -> Optional[Tuple[str, int]]:
        """The kit's operator and the number it compares with, or None where APE gives none."""
        if isinstance(self.op, str) and self.op in _ACE_OPS and isinstance(self.count, int):
            return _ACE_OPS[self.op], self.count
        return None


def _read_object(cond: AceAtom) -> Union[_Object, _Unsupported]:
    """The ``object/6`` condition, or why it cannot be carried. Shared with the list
    condition of the formula route, so a unit is refused wherever it stands."""
    ref, noun, cls, unit, op, count = cond.args
    if not isinstance(ref, AceVar) or not isinstance(noun, str):
        return _Unsupported("an object condition with a non-atomic noun")
    if unit != "na":
        return _Unsupported(
            f"the measurement unit {_unit_text(unit)}: {count} {_unit_text(unit)} of "
            f"{noun} is an amount, not a group of {count} members, and no condition of "
            "the kit holds an amount")
    if op == "less" and count == 0:
        return _Unsupported("fewer than 0 of anything, which is false by spelling")
    return _Object(ref, noun, cls, op, count)


def _unit_text(unit) -> str:
    return unit if isinstance(unit, str) else repr(unit)


def _term_name(term: AceTerm, renamer: _Renamer) -> Union[str, _Unsupported]:
    if isinstance(term, AceVar):
        return renamer.referent(term)
    if isinstance(term, (AceNamed, AceInt, AceReal, AceString)):
        return renamer.constant(term)
    if isinstance(term, AceExpr):
        return _Unsupported("an arithmetic expression term", "ACE-4")
    if isinstance(term, AceTermApp):
        return _Unsupported(
            f"a {term.functor}/{len(term.args)} term not in the measured corpus")
    return _Unsupported(f"a bare atom {term!r} in referent position")


def _map_atom(cond: AceAtom, renamer: _Renamer,
              be_event_dropped: frozenset) -> _Mapped:
    """One atomic condition → its kit shape, or a named refusal.

    ``be_event_dropped`` is the set of be-event referents (APE names) whose
    equality translation drops them — computed once per DRS by the caller,
    because whether ``be`` may become ``=`` depends on the WHOLE tree (see
    the module docstring's copula paragraph).
    """
    f, args = cond.functor, cond.args
    symbol = _symbol_of(cond)

    if f == "object" and len(args) == 6:
        obj = _read_object(cond)
        if isinstance(obj, _Unsupported):
            return obj
        single = ((obj.op == "eq" and obj.count == 1)
                  or (obj.cls in ("mass", "dom") and obj.op == "na"))
        if obj.noun in _INDEFINITE_PRONOUNS and single:
            return _Nothing()
        if single and symbol is not None:
            return _Applied(renamer.predicates[symbol], (renamer.referent(obj.referent),))
        if obj.size is None:
            return _Unsupported(
                f"a cardinality operator outside the measured corpus "
                f"({obj.op!r} {obj.count!r})")
        if symbol is None and not _is_coordination(cond):
            return _Unsupported(f"a counted {obj.noun!r}: an indefinite pronoun has no members")
        size = _Size(renamer.referent(obj.referent), *obj.size)
        if symbol is None:
            # A coordination group ("John and Mary"): its members arrive as
            # has_part conditions; the object contributes ONLY |g| op n.
            return size
        # A counted plural ("at least 3 men"): |g| op n, every member a noun.
        # ACE reads the unmarked plural COLLECTIVELY, so the group referent
        # stays and the verb keeps applying to it — the box mapper expands
        # this into Card plus a membership duplex.
        return _CountedNoun(size, renamer.predicates[symbol])

    if f == "predicate" and len(args) in (3, 4, 5):
        event, verb = args[0], args[1]
        if not isinstance(event, AceVar) or symbol is None:
            return _Unsupported("a predicate condition with a non-atomic verb")
        if verb == "be" and len(args) == 4:
            if event.name in be_event_dropped:
                left = _term_name(args[2], renamer)
                if isinstance(left, _Unsupported):
                    return left
                right = _term_name(args[3], renamer)
                if isinstance(right, _Unsupported):
                    return right
                return _Equal(left, right)
            # The be-event is itself talked about (modified) — keep it.
            # Not measured in the corpus; the guard exists so that if APE
            # ever produces it, the modifier keeps its subject instead of
            # dangling.
        participants: List[str] = [renamer.referent(event)]
        for arg in args[2:]:
            name = _term_name(arg, renamer)
            if isinstance(name, _Unsupported):
                return name
            participants.append(name)
        return _Applied(renamer.predicates[symbol], tuple(participants))

    if f == "property" and len(args) in (3, 4):
        ref = args[0]
        if not isinstance(ref, AceVar) or symbol is None:
            return _Unsupported("a property condition outside the measured shapes")
        names: List[str] = [renamer.referent(ref)]
        for extra in args[3:]:
            name = _term_name(extra, renamer)
            if isinstance(name, _Unsupported):
                return name
            names.append(name)
        return _Applied(renamer.predicates[symbol], tuple(names))

    if f == "relation" and args[1:2] == ("of",) and symbol is not None:
        left = _term_name(args[0], renamer)
        if isinstance(left, _Unsupported):
            return left
        right = _term_name(args[2], renamer)
        if isinstance(right, _Unsupported):
            return right
        return _Applied(renamer.predicates[symbol], (left, right))

    if f == "modifier_adv" and len(args) == 3:
        event = args[0]
        if not isinstance(event, AceVar) or symbol is None:
            return _Unsupported("a modifier_adv outside the measured shapes")
        return _Applied(renamer.predicates[symbol], (renamer.referent(event),))

    if f == "modifier_pp" and len(args) == 3:
        event = args[0]
        if not isinstance(event, AceVar) or symbol is None:
            return _Unsupported("a modifier_pp outside the measured shapes")
        name = _term_name(args[2], renamer)
        if isinstance(name, _Unsupported):
            return name
        return _Applied(renamer.predicates[symbol], (renamer.referent(event), name))

    if f == "has_part" and len(args) == 2:
        # APE argument order is (group, member); the kit condition reads
        # Part(member, group).
        group, member = args
        if not isinstance(group, AceVar):
            return _Unsupported("a has_part whose group is not a referent")
        member_name = _term_name(member, renamer)
        if isinstance(member_name, _Unsupported):
            return member_name
        return _Member(member_name, renamer.referent(group))
    if f == "query":
        return _Unsupported(
            "an interrogative marker: a question is not an assertion — "
            "ace_to_formula carries it", "ACE-3")
    if f == "formula":
        return _Unsupported(
            "arithmetic terms have no place in a DRS condition's "
            "referent/constant arguments -- ace_to_formula carries it",
            "ACE-4")
    return _Unsupported(
        f"{f}/{len(args)} is not in the measured corpus")


def _be_events_to_drop(root: AceDrs) -> frozenset:
    """Referents of ``be`` events that occur NOWHERE besides their own
    condition — exactly those may be translated away into an equality."""
    occurrences: Dict[str, int] = {}
    be_events: List[str] = []
    for cond in root.walk_conditions():
        if not isinstance(cond, AceAtom):
            continue
        if (cond.functor == "predicate" and len(cond.args) == 4
                and cond.args[1] == "be" and isinstance(cond.args[0], AceVar)):
            be_events.append(cond.args[0].name)
        for arg in cond.args:
            if isinstance(arg, AceVar):
                occurrences[arg.name] = occurrences.get(arg.name, 0) + 1
    return frozenset(e for e in be_events if occurrences.get(e, 0) == 1)


# ---------------------------------------------------------------------------
# Box mapping
# ---------------------------------------------------------------------------

def _shell_render(cond: AceCondition) -> str:
    """A complex condition's row rendering: functor with boxes elided —
    the boxes' own conditions get rows of their own."""
    if isinstance(cond, AceImpl):
        return "=>(…)"
    if isinstance(cond, AceOr):
        return "v(…)"
    if isinstance(cond, AceNeg):
        return "-(…)"
    if isinstance(cond, AceNaf):
        return "~(…)"
    if isinstance(cond, AceModal):
        return f"{cond.modality}(…)"
    if isinstance(cond, AceQuestion):
        return "question(…)"
    if isinstance(cond, AceCommand):
        return "command(…)"
    return "[…]"


class _BoxMapper:
    def __init__(self, root: AceDrs):
        self.renamer = _Renamer(root)
        self.dropped = self.renamer.dropped
        self.rows: List[ConditionReport] = []
        self.complete = True

    def map_box(self, box: AceDrs) -> Optional[DRS]:
        referents = tuple(
            self.renamer.referent(r) for r in box.referents
            if r.name not in self.dropped)
        conditions: List[Condition] = []
        for cond in box.conditions:
            conditions.extend(self.map_condition(cond))
        if not self.complete:
            return None
        return DRS(referents, tuple(conditions))

    def map_condition(self, cond: AceCondition) -> List[Condition]:
        if isinstance(cond, AceAtom):
            result = _map_atom(cond, self.renamer, self.dropped)
            if isinstance(result, _Unsupported):
                self.complete = False
                self.rows.append(ConditionReport(
                    cond.render(), "unsupported", reason=result.reason,
                    milestone=result.milestone, sentence=cond.sentence,
                    token=cond.token))
                return []
            targets = self._kit_conditions(result)
            self.rows.append(ConditionReport(
                cond.render(), "mapped",
                target=", ".join(c.to_box_notation() for c in targets) or "(none)",
                sentence=cond.sentence, token=cond.token))
            return targets
        if isinstance(cond, AceNeg):
            self.rows.append(ConditionReport("-(…)", "mapped", target="~[…]"))
            sub = self.map_box(cond.drs)
            return [Neg(sub)] if sub is not None else []
        if isinstance(cond, AceImpl):
            self.rows.append(ConditionReport("=>(…)", "mapped",
                                             target="[…] -> […]"))
            antecedent = self.map_box(cond.antecedent)
            consequent = self.map_box(cond.consequent)
            if antecedent is None or consequent is None:
                return []
            return [Impl(antecedent, consequent)]
        if isinstance(cond, AceOr):
            self.rows.append(ConditionReport("v(…)", "mapped",
                                             target="[…] ∨ […]"))
            left = self.map_box(cond.left)
            right = self.map_box(cond.right)
            if left is None or right is None:
                return []
            return [Or(left, right)]
        # Everything below is a named refusal at THIS route; sub-box
        # conditions still get their own rows so the report stays complete.
        self.complete = False
        reason, milestone = _complex_refusal(cond)
        self.rows.append(ConditionReport(
            _shell_render(cond), "unsupported", reason=reason,
            milestone=milestone))
        for sub in _iter_sub_boxes(cond):
            self.map_box(sub)
        return []

    def _kit_conditions(self, result: _Mapped) -> List[Condition]:
        """One mapped atom shape -> its kit condition(s). The plural object
        is the one shape that expands to TWO: ``Card`` plus the membership
        duplex distributing the noun over the parts (the group itself stays
        a term for the verb -- ACE reads the unmarked plural collectively)."""
        from ..drt.nodes import Card, Part

        if isinstance(result, _Nothing):
            return []
        if isinstance(result, _Equal):
            return [Eq(result.left, result.right)]
        if isinstance(result, _Applied):
            return [Pred(result.predicate, result.args)]
        if isinstance(result, _Size):
            return [Card(result.group, result.op, result.number)]
        if isinstance(result, _Member):
            return [Part(result.member, result.group)]
        if isinstance(result, _CountedNoun):
            group = result.size.group
            member = self.renamer.fresh("x")
            membership = Impl(DRS((member,), (Part(member, group),)),
                              DRS((), (Pred(result.predicate, (member,)),)))
            return [*self._kit_conditions(result.size), membership]
        raise AssertionError(f"unknown mapped shape {result!r}")


def _complex_refusal(cond: AceCondition) -> Tuple[str, str]:
    if isinstance(cond, AceModal):
        return (f"a modal box ({cond.modality}): no modal conditions in a "
                "classical DRS — ace_to_formula carries it", "ACE-3")
    if isinstance(cond, AceQuestion):
        return ("a question is not an assertion — ace_to_formula carries it",
                "ACE-3")
    if isinstance(cond, AceCommand):
        return ("an imperative: no command semantics decided", "")
    if isinstance(cond, AceNaf):
        return ("negation as failure is not classical negation; the "
                "non-monotonic route is undecided", "")
    if isinstance(cond, AceCondList):
        return ("the maximality reading of exactly/at most needs a counting "
                "quantifier over a compound scope, which is a FORMULA-level "
                "construct -- ace_to_formula carries it", "ACE-4")
    return ("not in the measured corpus", "")


def _iter_sub_boxes(cond: AceCondition):
    from .drs_reader import _sub_boxes
    yield from _sub_boxes(cond)


def map_ace_drs(ace_drs: AceDrs) -> DrsMapping:
    """APE's DRS → :class:`DrsMapping` (kit DRS iff complete, report always).

    The returned kit DRS has passed :meth:`unicode_logic_kit.drt.nodes.DRS
    .validate` — the renamer assigns globally unique referent names, which
    is exactly the invariant the kit core demands. A DRS that does not pass
    it (a referent used where no box declares it) is reported as unsupported.
    """
    root = hoist_shared_referents(ace_drs)
    mapper = _BoxMapper(root)
    drs = mapper.map_box(root)
    if drs is not None:
        try:
            drs.validate()
        except ValueError as exc:
            mapper.rows.append(ConditionReport("drs(…)", "unsupported", reason=str(exc)))
            drs = None
    return DrsMapping(drs=drs, rows=tuple(mapper.rows),
                      referents=dict(mapper.renamer.referents),
                      constants=dict(mapper.renamer.constants),
                      predicates=dict(mapper.renamer.predicates))


def ace_to_drs(text: str, *, ulex: Optional[str] = None, guess: bool = False,
               timeout: float = 30.0) -> DRS:
    """ACE text → kit DRS, via APE and :func:`map_ace_drs`.

    The whole text becomes ONE box (APE merges sentences and resolves
    cross-sentence anaphora before this module ever sees the DRS). Feed the
    result to :func:`unicode_logic_kit.drt.export.drs_to_fol` for FOL, or use
    :func:`unicode_logic_kit.ace.translate.ace_to_formula` directly when the
    text may contain modality or questions.

    Raises:
        unicode_logic_kit.ace.runner.AceParseError: the text is not ACE.
        unicode_logic_kit.ace.mapping.AceUnsupportedError: a condition is
            outside the classical DRS core; ``rows`` names every condition
            and the refusals' milestones.
        unicode_logic_kit.ace.runner.ApeUnavailableError: no APE binary
            reachable.
    """
    result = run_ape(text, ulex=ulex, guess=guess, timeout=timeout)
    if not result.accepted:
        first = result.error_messages[0]
        raise AceParseError(
            f"not ACE: {first.value!r}"
            + (f" (repair hint: {first.repair!r})" if first.repair else ""),
            result.error_messages)
    mapping = map_ace_drs(parse_ape_drs(result.drs))
    if mapping.drs is None:
        problems = "; ".join(
            f"{r.condition}: {r.reason}"
            + (f" [{r.milestone}]" if r.milestone else "")
            for r in mapping.unsupported)
        raise AceUnsupportedError(
            f"the classical DRS core cannot carry this text — {problems}",
            mapping.rows)
    return mapping.drs
