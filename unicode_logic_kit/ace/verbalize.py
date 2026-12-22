"""Kit DRS → ACE text (``drs_to_ace``), with the round trip as the claim.

The reverse of :mod:`unicode_logic_kit.ace.mapping`: a DRS built from the
kit's condition inventory becomes an ACE text plus the user-lexicon entries
(APE ``-ulextext`` clauses) that make every content word parseable. The
correctness bar is NOT "natural English" — it is the machine-checked round
trip :func:`ace_round_trip`: the produced text, fed back through APE and
:func:`~unicode_logic_kit.ace.mapping.map_ace_drs`, must yield a DRS whose
:func:`~unicode_logic_kit.drt.export.drs_to_fol` is Z3-equivalent to the
input's. Everything below is in service of closing that loop, and the whole
mappable corpus closes it (pinned in ``tests/test_ace_verbalize.py``).

Design decisions, each probed against the live APE before being written:

- **Referent roles come from the kit's naming convention** — ``e*`` is an
  event, ``g*`` a group, everything else an individual. The mapping names
  referents this way by construction; hand-built DRSs must follow the same
  convention (an "event" named ``x1`` is refused for having no noun, not
  guessed at).
- **Every individual is introduced by a noun with a variable apposition**
  ("a man X1", "there is a man X1") and referenced as the bare variable
  afterwards. Appositions survive every embedding APE was probed with.
- **The first unary condition over a referent is its noun; every further
  unary becomes a predicative clause** ("X1 is a rich."). Predicative
  indefinites come back as a fresh referent plus an equality — Z3-equal to
  the plain unary atom — and using ONE lexical category (noun) for every
  unary predicate avoids noun/adjective ambiguity in the generated
  lexicon. The only adjectives the generator emits are the comparatives
  (``Tall_comp_than`` → "taller than"), which have no noun form.
- **Scope is written with the words ACE has for it.** ``and`` binds more
  strongly than ``or``, that more strongly than ``, and``, and that more
  strongly than ``, or``: ``A ∧ (B ∨ C)`` is "A, and B or C", four levels in
  all. "it is false that" reaches one clause and every further one that starts
  with another ``that``: ``¬(A ∨ B)`` is "it is false that A or that B". An
  if-then has no closing word, so whatever follows it belongs to its
  consequent, and it goes last. A nesting these words cannot tell apart is
  refused (:func:`_coordinate`).
- **A sentence that negates more than one clause is an if-then**:
  ``¬∃R(C₁ ∧ … ∧ Cₙ)`` becomes ``∀R_front(C₁ ∧ … ∧ Cₙ₋₁ → ¬∃R_back Cₙ)``,
  a classical equivalence. Inside another sentence the negation keeps its
  form ("it is false that A and that B").
- **Every condition is said or refused.** At the end of a box each of its
  conditions has to have been put into the text; one that found no place is
  refused by name, never left out.
- **Surface forms are mechanical and lexicon-defined, not English.** The
  third-person singular and the plural add ``s``/``es``/``ies``, the
  comparative adds ``er``/``r``/``ier``, underscores become hyphens
  (``Bond_to`` → the verb ``bond-to``). "3 mans" is deliberate: the
  emitted ``noun_pl(mans, man, neutr)`` entry DEFINES that surface, APE
  parses it, and the logical symbol underneath is exactly ``man``. No
  morphology is guessed; what the lexicon says is what the text uses.
- **Strict lower bounds only**: ``Card(g, <=, n)`` and ``Card(g, <, n)``
  are refused — probed: APE reads "at most"/"less than" as the maximality
  LIST condition (the distributive counting reading of the formula route),
  so no ACE surface maps back to a plain upper-bound ``Card`` and the DRS
  round trip cannot close. ``=``/``>=``/``>`` all close.

What is refused, by name (:class:`AceVerbalizationError`): a referent with
no noun, a value constant outside the right-hand side of an equality, a
constant or predicate whose name is not invertible (the surface must map
back to the SAME kit symbol through the mapping's own name rules — checked
programmatically per name and over all names of the text, never assumed; a
word APE reads as grammar in that place, like the verb ``be`` or the name
``nobody``, is no name), ``Of`` on an event, binary predicates over
individuals other than ``Of``/``*_comp_than`` (an ACE verb always carries
an event, so a 2-place kit atom cannot survive the trip as a 2-place
atom), events used as participants, groups outside the three probed shapes
(counted plural, coordination, "each of"), and complex conditions nested
deeper than the probed fragment.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Dict, List, Optional, Set, Tuple, Union

from ..drt.export import drs_to_fol
from ..drt.nodes import DRS, Card, Condition, Eq, Impl, Neg, Or, Part, Pred
from .mapping import (
    _degree_name, _named_constant, _number_constant, _predicate_names,
    _string_constant, _Symbol, ace_to_drs,
)
from .reverse_modal import ModalBox, ModalImpl
from .runner import AceError
from ..fol._truth_constants import truth_constants_in

if TYPE_CHECKING:                                  # pragma: no cover - typing only
    from .translate import AceFormula

__all__ = ["drs_to_ace", "formula_to_ace", "ace_round_trip", "AceText",
           "AceRoundTrip", "AceVerbalizationError",
           "modal_drs_to_ace", "modal_formula_to_ace", "modal_ace_round_trip",
           "ModalAceRoundTrip"]


class AceVerbalizationError(AceError):
    """The DRS contains something no probed ACE surface maps back to."""


def _refuse_truth_constants(formula, route: str) -> None:
    """Refuse, by name, a formula that holds a truth constant (``$true`` / ``⊤``,
    ``$false`` / ``⊥``).

    ACE has no sentence that is true or false of itself: every ACE sentence says
    something about the individuals a noun phrase introduces, and a DRS has no
    condition that is a constant. The refusal is the one the formula routes already
    give for anything outside the standard translation's image
    (:class:`~unicode_logic_kit.drt.reverse.FolToDrsError`), with the reason that is
    the constant's own rather than a predicate-naming rule.
    """
    found = truth_constants_in([formula])
    if not found:
        return
    from ..drt.reverse import FolToDrsError

    names = " and ".join(atom.predicate for atom in found)
    raise FolToDrsError(
        f"{route}: the truth constant {names} has no ACE sentence: Attempto Controlled "
        "English has no sentence that is true or false by itself (every ACE sentence "
        "says something about the individuals a noun phrase introduces), so no DRS "
        "condition stands for a constant. Write the formula without the constant, or "
        "verbalise it with unicode_logic_kit.fol.to_english, which reads it as "
        "'truth' / 'falsity'.")


@dataclass(frozen=True)
class AceText:
    """The verbalization: ``text`` is the ACE sentences, ``ulex`` the APE
    user-lexicon clauses (``-ulextext`` format, one per line). The
    generator always supplies its content words rather than relying on
    APE's built-in lexicon; duplicates with built-ins are harmless
    (probed)."""

    text: str
    ulex: str

    def __str__(self) -> str:  # pragma: no cover — convenience
        return self.text


@dataclass(frozen=True)
class AceRoundTrip:
    """One closed (or failed) loop: DRS → ACE → APE → DRS, judged by Z3."""

    verbalization: AceText
    back: DRS
    equivalent: bool
    detail: str = ""


# ---------------------------------------------------------------------------
# Mechanical morphology — lexicon-defined, never guessed (module docstring)
# ---------------------------------------------------------------------------

def _s_form(base: str) -> str:
    if re.search(r"(?:[sxz]|ch|sh)$", base):
        return base + "es"
    if re.search(r"[^aeiou]y$", base):
        return base[:-1] + "ies"
    return base + "s"


def _er_form(base: str) -> str:
    if base.endswith("e"):
        return base + "r"
    if re.search(r"[^aeiou]y$", base):
        return base[:-1] + "ier"
    return base + "er"


_PLAIN_ATOM = re.compile(r"^[a-z][a-z0-9_]*$")


def _atom(s: str) -> str:
    """Quote a Prolog atom for a ulex clause when needed."""
    return s if _PLAIN_ATOM.match(s) else f"'{s}'"


def _vowel_start(word: str) -> bool:
    return bool(word) and word[0].lower() in "aeiou"


#: The words that APE reads as part of ACE's grammar although the user lexicon has them, so a
#: name spelled like one does not come back. Found by putting every function word of APE
#: (``prolog/lexicon/functionwords.pl``) into the texts of this module, in every part of
#: speech: the others (``own``, ``more``, ``two``, …) come back as the content words they are.
_PRONOUNS = frozenset("""everybody everyone everything nobody noone nothing
                         somebody someone something""".split())
_GRAMMAR_WORDS = {
    "noun": _PRONOUNS,
    # the copula, whatever verb it is a form of
    "verb": _PRONOUNS | {"be", "is", "are"},
    "adverb": _PRONOUNS,
    "preposition": _PRONOUNS | {"and"},
    "adjective": frozenset(),
    # "There is …", and the pronouns that look for an antecedent
    "name": _PRONOUNS | {"he", "she", "it", "you", "there"},
}

_COMP_SUFFIX = "_comp_than"
_REFERENT_RE = re.compile(r"^[a-z][0-9]*$")
_INT_CONST = re.compile(r"^c_([0-9]+)$")


def _is_event(name: str) -> bool:
    return bool(re.match(r"^e[0-9]*$", name))


def _is_group(name: str) -> bool:
    return bool(re.match(r"^g[0-9]*$", name))


# ---------------------------------------------------------------------------
# Lexicon collector
# ---------------------------------------------------------------------------

def _content_word(part: str, surface: str, name: str) -> str:
    """``surface``, unless ACE has a meaning of its own for that word."""
    if surface.lower() in _GRAMMAR_WORDS[part]:
        raise AceVerbalizationError(
            f"drs_to_ace: {name!r} is not invertible — {surface!r} is a word of ACE's "
            "grammar with a meaning of its own, so it cannot stand for a name")
    return surface


class _Lexicon:
    def __init__(self) -> None:
        self.entries: Set[str] = set()
        #: each word used, as the mapping counts symbols, and the kit predicate it stands for
        self._symbols: Dict[_Symbol, str] = {}

    def _word(self, part: str, kit_name: str, degree: str = "pos") -> Tuple[str, str]:
        """The logical symbol and the base surface of ``kit_name`` in this part of speech."""
        base = kit_name if degree == "pos" else kit_name[:-len(degree) - 1]
        logical = base[0].lower() + base[1:]
        if _degree_name(logical, degree) != kit_name:
            raise AceVerbalizationError(
                f"drs_to_ace: predicate {kit_name!r} is not invertible — "
                f"the round trip would rename it to "
                f"{_degree_name(logical, degree)!r}")
        self._symbols[part, logical, degree] = kit_name
        return logical, _content_word(part, logical.replace("_", "-"), kit_name)

    def noun(self, kit_name: str, plural: bool = False) -> str:
        logical, base = self._word("noun", kit_name)
        if plural:
            form = _s_form(base)
            self.entries.add(
                f"noun_pl({_atom(form)}, {_atom(logical)}, neutr).")
            return form
        self.entries.add(f"noun_sg({_atom(base)}, {_atom(logical)}, neutr).")
        return base

    def verb(self, kit_name: str, participants: int, plural: bool) -> str:
        logical, base = self._word("verb", kit_name)
        kind = {1: "iv", 2: "tv", 3: "dv"}.get(participants)
        if kind is None:
            raise AceVerbalizationError(
                f"drs_to_ace: verb {kit_name!r} with {participants} "
                "participants — ACE verbs take one to three")
        prep = ", to" if kind == "dv" else ""
        form = _content_word("verb", base if plural else _s_form(base), kit_name)
        mode = "infpl" if plural else "finsg"
        self.entries.add(
            f"{kind}_{mode}({_atom(form)}, {_atom(logical)}{prep}).")
        return form

    def comparative(self, kit_name: str) -> str:
        logical, base = self._word("adjective", kit_name, _COMP_SUFFIX[1:])
        form = _er_form(base)
        self.entries.add(f"adj_itr({_atom(base)}, {_atom(logical)}).")
        self.entries.add(f"adj_itr_comp({_atom(form)}, {_atom(logical)}).")
        return form

    def adverb(self, kit_name: str) -> str:
        logical, base = self._word("adverb", kit_name)
        self.entries.add(f"adv({_atom(base)}, {_atom(logical)}).")
        return base

    def preposition(self, kit_name: str) -> str:
        logical, base = self._word("preposition", kit_name)
        self.entries.add(f"prep({_atom(base)}, {_atom(logical)}).")
        return base

    def proper_name(self, constant: str) -> str:
        surface = constant[0].upper() + constant[1:]
        if _named_constant(surface) != constant:
            raise AceVerbalizationError(
                f"drs_to_ace: constant {constant!r} is not invertible — "
                f"the round trip would rename it to "
                f"{_named_constant(surface)!r}")
        _content_word("name", surface, constant)
        self.entries.add(
            f"pn_sg({_atom(surface)}, {_atom(surface)}, neutr).")
        return surface

    def text(self) -> str:
        """The entries, once every word comes back as its own kit predicate."""
        for symbol, back in _predicate_names(self._symbols).items():
            if back != self._symbols[symbol]:
                raise AceVerbalizationError(
                    f"drs_to_ace: predicate {self._symbols[symbol]!r} is not invertible — "
                    f"beside the other words of this text its {symbol[0]} would come back "
                    f"as {back!r}")
        return "\n".join(sorted(self.entries))


# ---------------------------------------------------------------------------
# Structure helpers
# ---------------------------------------------------------------------------

def _sub_boxes(cond: Condition) -> Tuple[DRS, ...]:
    if isinstance(cond, Neg):
        return (cond.drs,)
    if isinstance(cond, Impl):
        return (cond.antecedent, cond.consequent)
    if isinstance(cond, Or):
        return (cond.left, cond.right)
    return ()


def _cond_names(cond: Condition) -> Set[str]:
    """Every name (referent or constant) a condition touches, sub-boxes'
    FREE names included."""
    if isinstance(cond, Pred):
        return set(cond.args)
    if isinstance(cond, Eq):
        return {cond.a, cond.b}
    if isinstance(cond, Card):
        return {cond.ref}
    if isinstance(cond, Part):
        return {cond.member, cond.group}
    names: Set[str] = set()
    for box in _sub_boxes(cond):
        names |= _box_free_names(box)
    return names


def _box_free_names(box: DRS) -> Set[str]:
    names: Set[str] = set()
    for cond in box.conditions:
        names |= _cond_names(cond)
    return names - set(box.referents)


def _all_referents(box: DRS) -> Set[str]:
    refs = set(box.referents)
    for cond in box.conditions:
        for sub in _sub_boxes(cond):
            refs |= _all_referents(sub)
    return refs


def _membership_duplex(cond: Condition, group: str) -> Optional[str]:
    """The duplex variable if ``cond`` is ``[v | Part_of(v, g)] => …``."""
    if not isinstance(cond, Impl):
        return None
    ante = cond.antecedent
    if (len(ante.referents) == 1 and len(ante.conditions) == 1
            and isinstance(ante.conditions[0], Part)
            and ante.conditions[0].member == ante.referents[0]
            and ante.conditions[0].group == group):
        return ante.referents[0]
    return None


def _card_words(card: Card) -> str:
    if card.op == "=":
        return str(card.n)
    if card.op == ">=":
        return f"at least {card.n}"
    if card.op == ">":
        return f"more than {card.n}"
    # <=, <: probed — APE reads "at most"/"less than" as the maximality
    # list condition, so no surface maps back to a plain upper-bound Card.
    raise AceVerbalizationError(
        f"drs_to_ace: Card op {card.op!r} has no ACE surface that survives "
        "the DRS round trip — APE reads upper bounds as the maximality "
        "list, which is the formula route's counting reading")


# ---------------------------------------------------------------------------
# Per-referent state
# ---------------------------------------------------------------------------

@dataclass
class _Np:
    kind: str                      # "individual" | "plural" | "coord" | "each"
    noun: Optional[str] = None     # kit name of the introducing noun

    of_target: Optional[str] = None
    card: Optional[Card] = None
    members: List[str] = field(default_factory=list)   # kit constants
    duplex: Optional[Impl] = None
    var: Optional[str] = None      # "X1" once realized
    introduced: bool = False
    states: List[Condition] = field(default_factory=list)   # what its introduction says


# ---------------------------------------------------------------------------
# Scope: clauses and the words that hold them together
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _Not:
    """The negation of a conjunction of clauses."""
    clauses: Tuple["_Clause", ...]


@dataclass(frozen=True)
class _If:
    antecedent: Tuple["_Clause", ...]
    consequent: Tuple["_Clause", ...]


@dataclass(frozen=True)
class _Either:
    left: Tuple["_Clause", ...]
    right: Tuple["_Clause", ...]


#: A clause: its text, or a structure of clauses whose scope is still to be written.
_Clause = Union[str, _Not, _If, _Either]


@dataclass(frozen=True)
class _Said:
    """A stretch of text and how it can be continued.

    ``level`` is the loosest connective in it that is not closed off by an "if … then" or
    a repeated "that": 0 none, 1 ``and``, 2 ``or``, 3 ``, and``, 4 ``, or``. ``open_if``
    is True when it ends in the consequent of an if-then, which takes in every clause
    that follows; ``open_not`` when it ends in a negation, which takes in every clause
    that follows with a ``that`` of its own.
    """
    text: str
    level: int = 0
    open_if: bool = False
    open_not: bool = False


def _coordinate(parts: List[_Said], word: str, that: str) -> _Said:
    """``parts`` joined by ``word``, with a comma where their own connectives need one.

    A part that would take in its successor goes last (a conjunction and a disjunction
    may be reordered: such a part introduces no referent the others use)."""
    if len(parts) == 1:
        return parts[0]
    takes_in = (lambda part: part.open_not) if that else (lambda part: part.open_if)
    parts = sorted(parts, key=takes_in)
    if takes_in(parts[-2]):
        raise AceVerbalizationError(
            f"drs_to_ace: two clauses joined by {word!r} both take in what follows them "
            f"({parts[-2].text!r} and {parts[-1].text!r}) — ACE has no word that closes "
            "the first")
    inner = max(part.level for part in parts)
    level = 1 if word == "and" else 2
    if inner >= level:
        level += 2
    if inner >= level:
        raise AceVerbalizationError(
            f"drs_to_ace: {word!r} around {parts[0].text!r} needs a connective looser than "
            "the ', and' or ', or' inside, and ACE has none")
    joint = f", {word} " if level > 2 else f" {word} "
    return _Said(joint.join(part.text for part in parts), level,
                 parts[-1].open_if, parts[-1].open_not)


def _say(clause: _Clause, that: str = "") -> _Said:
    """The text of one clause. ``that`` is "that " for the clauses of a negation, which
    each say it again, and empty elsewhere."""
    if isinstance(clause, str):
        return _Said(that + clause)
    if isinstance(clause, _Either):
        return _coordinate([_say_all(clause.left, that), _say_all(clause.right, that)],
                           "or", that)
    if isinstance(clause, _If):
        consequent = _say_all(clause.consequent)
        return _Said(f"{that}if {_say_all(clause.antecedent).text} then {consequent.text}",
                     0, True, consequent.open_not)
    try:
        body = _say_all(clause.clauses, "that ")
    except AceVerbalizationError:
        if len(clause.clauses) == 1:
            raise
        return _say(_negation_as_conditional(clause), that)
    return _Said(f"{that}it is false {body.text}", 0, body.open_if, True)


def _say_all(clauses: Tuple[_Clause, ...], that: str = "") -> _Said:
    """The conjunction of ``clauses`` (see :func:`_say` for ``that``)."""
    return _coordinate([_say(clause, that) for clause in clauses], "and", that)


def _negation_as_conditional(negation: _Not) -> _If:
    """``¬(C₁ ∧ … ∧ Cₙ)`` as ``C₁ ∧ … ∧ Cₙ₋₁ → ¬Cₙ``."""
    return _If(negation.clauses[:-1], (_Not(negation.clauses[-1:]),))


def _sentence(clause: _Clause) -> str:
    """One clause as a sentence of the text."""
    if isinstance(clause, _Not) and len(clause.clauses) > 1:
        clause = _negation_as_conditional(clause)
    text = _say(clause).text
    return text[0].upper() + text[1:] + "."


# ---------------------------------------------------------------------------
# The generator
# ---------------------------------------------------------------------------

def drs_to_ace(drs: DRS) -> AceText:
    """Verbalize a kit DRS as ACE text plus the lexicon that carries it.

    See the module docstring for the covered fragment and the refusals;
    :func:`ace_round_trip` is the live self-check that the text means what
    the DRS means.
    """
    drs.validate()
    v = _Verbalizer(drs)
    clauses = _box_clauses(drs, v, env={}, depth=0)
    return AceText(text=" ".join(_sentence(c) for c in clauses), ulex=v.lexicon.text())


class _Verbalizer:
    """Shared state across the recursion: lexicon, variable counter, the
    set of declared referent names (for the referent/constant split)."""

    def __init__(self, root: DRS):
        self.lexicon = _Lexicon()
        self._var_n = 0
        self.declared = {r for r in _all_referents(root)
                         if _REFERENT_RE.match(r)}

    def fresh_var(self) -> str:
        self._var_n += 1
        return f"X{self._var_n}"

    def is_ref(self, name: str) -> bool:
        return name in self.declared

    def constant_np(self, name: str) -> str:
        """A constant in NP (participant) position: proper names only."""
        if name.startswith("c_"):
            raise AceVerbalizationError(
                f"drs_to_ace: value constant {name!r} outside the "
                "right-hand side of an equality — no probed ACE surface "
                "puts a value in a participant position")
        return self.lexicon.proper_name(name)

    def constant_value(self, name: str) -> str:
        """A constant on the right of an equality: value or proper name."""
        m = _INT_CONST.match(name)
        if m and _number_constant(int(m.group(1))) == name:
            return m.group(1)
        if name.startswith("c_"):
            tail = name[2:]
            if re.match(r"^m[0-9]", tail) or re.match(r"^[0-9]+p[0-9]", tail):
                raise AceVerbalizationError(
                    f"drs_to_ace: value constant {name!r} — negative and "
                    "real values are outside the measured corpus")
            # The string form: string('Tail') → c_Tail closes the loop
            # even when the constant was born as a protected proper name
            # (c_E1) — the renamer gives both the same kit spelling. Digits
            # that are no numeral's (c_007) came from a string as well.
            if _string_constant(tail) != name:
                raise AceVerbalizationError(
                    f"drs_to_ace: value constant {name!r} is not invertible — the string "
                    f"{tail!r} would come back as {_string_constant(tail)!r}")
            return f'"{tail}"'
        return self.lexicon.proper_name(name)


def _box_clauses(box: DRS, v: _Verbalizer, env: Dict[str, _Np],
                 depth: int, modality: Optional[str] = None) -> Tuple[_Clause, ...]:
    """One box → its clause list. ``env`` is MUTATED (introductions land in
    it); callers that need scope isolation pass a copy — see
    :func:`_complex_clause`, where an if-then shares one env between
    antecedent and consequent while or-branches and negations get copies.

    ``modality`` (one of "must"/"can"/"should"/"may", ACE-7) is threaded
    through to :func:`verb_clause` only — a modal auxiliary sits INSIDE the
    verb phrase (probed: "John must wait.", not a sentence paraphrase), so
    it never touches NP realization, groups, equalities or nested complexes.
    ``None`` (every EXISTING call site) reproduces the pre-ACE-7 behavior
    exactly. Callers that pass a modality (:mod:`unicode_logic_kit.ace.reverse_modal`'s
    two wrappers only) must hand this function a box that renders to EXACTLY
    ONE clause — the only shape measured under a modal auxiliary; see
    :func:`modal_drs_to_ace`, which enforces that after calling this.
    """
    preds = [c for c in box.conditions if isinstance(c, Pred)]
    eqs = [c for c in box.conditions if isinstance(c, Eq)]
    cards = [c for c in box.conditions if isinstance(c, Card)]
    parts = [c for c in box.conditions if isinstance(c, Part)]
    complexes = [c for c in box.conditions if isinstance(c, (Neg, Impl, Or))]

    events = [r for r in box.referents if _is_event(r)]
    groups = [r for r in box.referents if _is_group(r)]
    individuals = [r for r in box.referents
                   if not _is_event(r) and not _is_group(r)]

    # What the text says, by the identity of the condition: checked against the box at the end.
    said: Set[int] = set()

    def say(*conditions: Condition) -> None:
        said.update(id(c) for c in conditions)

    # -- groups: classify each declared group into one of the three shapes
    for g in groups:
        g_cards = [c for c in cards if c.ref == g]
        g_parts = [p for p in parts if p.group == g]
        duplex = next((c for c in complexes
                       if _membership_duplex(c, g) is not None), None)
        if len(g_cards) != 1:
            raise AceVerbalizationError(
                f"drs_to_ace: group {g!r} needs exactly one Card condition")
        card = g_cards[0]
        np = _Np(kind="?", card=card)
        say(card, *g_parts)
        if duplex is not None:
            say(duplex)
            np.duplex = duplex
            dup_var = _membership_duplex(duplex, g)
            cons = duplex.consequent
            if (not g_parts and not cons.referents
                    and len(cons.conditions) == 1
                    and isinstance(cons.conditions[0], Pred)
                    and cons.conditions[0].args == (dup_var,)):
                np.kind = "plural"
                np.noun = cons.conditions[0].name
            elif g_parts:
                np.kind = "each"
                np.members = [p.member for p in g_parts]
            else:
                raise AceVerbalizationError(
                    f"drs_to_ace: group {g!r}: the membership duplex fits "
                    "neither the counted-plural nor the each-of shape")
        elif g_parts:
            np.kind = "coord"
            np.members = [p.member for p in g_parts]
        else:
            raise AceVerbalizationError(
                f"drs_to_ace: group {g!r} has neither members nor a "
                "membership duplex — no noun to verbalize")
        if np.kind in ("coord", "each"):
            if card.op != "=" or card.n != len(np.members):
                raise AceVerbalizationError(
                    f"drs_to_ace: group {g!r}: Card({g}, {card.op}, "
                    f"{card.n}) does not close over its "
                    f"{len(np.members)} listed members")
            if any(v.is_ref(m) for m in np.members):
                raise AceVerbalizationError(
                    f"drs_to_ace: group {g!r} lists a referent as member "
                    "— only constant members are in the measured fragment")
        env[g] = np
    for c in cards + parts:
        if id(c) not in said:
            raise AceVerbalizationError(
                f"drs_to_ace: {c.to_box_notation()} outside the cluster of a "
                "group this box declares")

    # -- individuals: nouns, of-attachments
    for r in individuals:
        unaries = [p for p in preds if p.args == (r,)]
        np = _Np(kind="individual")
        if unaries:
            np.noun = unaries[0].name
            np.states.append(unaries[0])
        env[r] = np
    for p in preds:
        if (p.name == "Of" and len(p.args) == 2
                and not _is_event(p.args[0])):
            anchor = p.args[0]
            if anchor not in env or env[anchor].kind != "individual" \
                    or env[anchor].introduced:
                raise AceVerbalizationError(
                    f"drs_to_ace: Of anchor {anchor!r} is not an "
                    "individual declared in the same box")
            if env[anchor].of_target is not None:
                raise AceVerbalizationError(
                    f"drs_to_ace: {anchor!r} carries more than one Of "
                    "relation — outside the measured fragment")
            env[anchor].of_target = p.args[1]
            env[anchor].states.append(p)
    # A noun-less individual can still ride on an equality: the mapping's
    # copula rule produces exactly this shape for comparatives —
    # Eq(john, x1) ∧ Tall_comp_than(x1, mary) — where x1 exists only to be
    # John. Alias it to the other side and CONSUME that equality (emitting
    # both the alias and the clause would be redundant but harmless; the
    # alias alone keeps the text one sentence).
    consumed_eqs: Set[int] = set()
    for r in individuals:
        if env[r].noun is not None:
            continue
        if env[r].of_target is not None:
            raise AceVerbalizationError(
                f"drs_to_ace: {env[r].states[0].to_box_notation()} — {r!r} has no noun, and "
                "'of' needs one to stand behind")
        alias = None
        for eq in eqs:
            if id(eq) in consumed_eqs:
                continue
            other = eq.b if eq.a == r else eq.a if eq.b == r else None
            if other is None or other == r:
                continue
            if not v.is_ref(other) or env.get(other, _Np("?")).noun is not None:
                alias = other
                consumed_eqs.add(id(eq))
                say(eq)
                break
        if alias is None:
            raise AceVerbalizationError(
                f"drs_to_ace: referent {r!r} has no noun (no unary "
                "condition) and no equality to ride on — nothing to "
                "introduce it with. Events must be named e*, groups g*.")
        env[r].kind = "alias"
        env[r].noun = alias  # stores the aliased NAME, not a noun
        env[r].introduced = True

    # -- classify the event-anchored and remaining predicates
    verb_preds: Dict[str, List[Pred]] = {e: [] for e in events}
    comparatives: List[Pred] = []
    predicatives: List[Pred] = []
    for p in preds:
        if p.args and _is_event(p.args[0]):
            if p.name == "Of":
                raise AceVerbalizationError(
                    f"drs_to_ace: {p.to_box_notation()} — ACE reads 'of' as a relation of "
                    "the noun before it, never of the verb")
            if p.args[0] not in verb_preds:
                raise AceVerbalizationError(
                    f"drs_to_ace: event {p.args[0]!r} is not declared in "
                    "the box of its verb")
            verb_preds[p.args[0]].append(p)
            continue
        if p.name.endswith(_COMP_SUFFIX) and len(p.args) == 2:
            comparatives.append(p)
            continue
        if p.name == "Of" and len(p.args) == 2:
            continue  # attached above
        if len(p.args) == 1:
            if _is_group(p.args[0]) and v.is_ref(p.args[0]):
                raise AceVerbalizationError(
                    f"drs_to_ace: {p.to_box_notation()} — a noun says something of each "
                    "member of a group, never of the group")
            np = env.get(p.args[0])
            if np is None or all(p is not stated for stated in np.states):
                predicatives.append(p)     # Man(john) → "John is a man."
            continue
        raise AceVerbalizationError(
            f"drs_to_ace: {p.to_box_notation()} — a {len(p.args)}-place "
            "predicate over individuals has no event, and an ACE verb "
            "always carries one; only Of and *_comp_than survive the trip")
    for e in events:
        others = [c for c in box.conditions
                  if not (isinstance(c, Pred) and c.args
                          and c.args[0] == e)]
        if any(e in _cond_names(c) for c in others):
            raise AceVerbalizationError(
                f"drs_to_ace: event {e!r} used outside its own verb "
                "conditions — not in the measured fragment")
        if not any(len(p.args) >= 2 for p in verb_preds[e]):
            raise AceVerbalizationError(
                f"drs_to_ace: event {e!r} has no verb condition")

    # -- NP realization ----------------------------------------------------
    def np_first(r: str) -> str:
        np = env[r]
        np.var = v.fresh_var()
        np.introduced = True
        say(*np.states)
        if np.kind == "plural":
            noun = v.lexicon.noun(np.noun, plural=True)
            return f"{_card_words(np.card)} {noun} {np.var}"
        noun = v.lexicon.noun(np.noun)
        det = "an" if _vowel_start(noun) else "a"
        words = [det, noun, np.var]
        if np.of_target is not None:
            words += ["of", np_use(np.of_target)]
        return " ".join(words)

    def np_use(name: str) -> str:
        if not v.is_ref(name):
            return v.constant_np(name)
        np = env.get(name)
        if np is None:
            raise AceVerbalizationError(
                f"drs_to_ace: referent {name!r} used but not accessible")
        if np.kind == "alias":
            return (np_use(np.noun) if v.is_ref(np.noun)
                    else v.constant_np(np.noun))
        if np.kind == "coord":
            if np.introduced:
                raise AceVerbalizationError(
                    "drs_to_ace: coordination group used more than once — "
                    "a repeated 'John and Mary' would denote a NEW group")
            np.introduced = True
            return " and ".join(v.constant_np(m) for m in np.members)
        if not np.introduced:
            return np_first(name)
        return np.var

    def is_plural_subject(name: str) -> bool:
        np = env.get(name)
        return np is not None and np.kind in ("plural", "coord")

    def verb_clause(e: str) -> str:
        ordered = verb_preds[e]
        say(*ordered)
        verb = next(p for p in ordered if len(p.args) >= 2)
        participants = verb.args[1:]
        if len(participants) > 3:
            raise AceVerbalizationError(
                f"drs_to_ace: verb {verb.name!r} with {len(participants)} "
                "participants — ACE verbs take one to three")
        # Under a modal auxiliary the verb always takes the bare/infinitive
        # lexicon form — probed live: "must florb"/"must chase" parse only
        # against iv_infpl/tv_infpl, "must florbs" is refused even though
        # plain "florbs" alone is fine (test_ace_modal_verbalize.py).
        plural = True if modality is not None else is_plural_subject(participants[0])
        words = [np_use(participants[0])]
        if modality is not None:
            words.append(modality)
        words.append(v.lexicon.verb(verb.name, len(participants), plural))
        if len(participants) >= 2:
            words.append(np_use(participants[1]))
        if len(participants) == 3:
            words += ["to", np_use(participants[2])]
        for m in ordered:
            if m is verb:
                continue
            if len(m.args) == 1:
                words.append(v.lexicon.adverb(m.name))
            elif len(m.args) == 2:
                words += [v.lexicon.preposition(m.name), np_use(m.args[1])]
            else:
                raise AceVerbalizationError(
                    f"drs_to_ace: modifier {m.to_box_notation()} with "
                    f"{len(m.args) - 1} objects is not in the measured "
                    "fragment")
        return " ".join(words)

    # -- assemble the clause list -----------------------------------------
    clauses: List[_Clause] = []

    # 1. plural groups always introduce first ("there are …")
    for g in groups:
        if env[g].kind == "plural":
            clauses.append("there are " + np_first(g))

    # 2. of-carrying individuals (and their referent targets) introduce
    #    before any use, target-first — "a dog X1 of X2" needs X2 known.
    def intro_of(r: str, visiting: Set[str]) -> None:
        np = env[r]
        if np.introduced:
            return
        if r in visiting:
            raise AceVerbalizationError(
                f"drs_to_ace: circular Of chain at {r!r}")
        visiting.add(r)
        target = np.of_target
        if target is not None and v.is_ref(target) \
                and env[target].kind == "individual":
            intro_of(target, visiting)
        clauses.append("there is " + np_first(r))

    for r in individuals:
        if env[r].of_target is not None:
            intro_of(r, set())

    # 3. verb clauses; an each-of group renders as one distributed clause
    for g in groups:
        if env[g].kind == "each":
            clauses.append(_each_of_clause(g, env[g], v))
            others = [c for c in box.conditions
                      if id(c) != id(env[g].duplex)
                      and not (isinstance(c, (Card, Part))
                               and g in _cond_names(c))]
            if any(g in _cond_names(c) for c in others):
                raise AceVerbalizationError(
                    f"drs_to_ace: each-of group {g!r} used outside its "
                    "own cluster — not in the measured fragment")
    for e in events:
        clauses.append(verb_clause(e))

    # 4. remaining introductions (referents used only in equalities,
    #    comparatives, sub-boxes — or not at all)
    for r in individuals:
        if not env[r].introduced:
            clauses.append("there is " + np_first(r))
    for g in groups:
        if env[g].kind == "coord" and not env[g].introduced:
            raise AceVerbalizationError(
                f"drs_to_ace: coordination group {g!r} is not the "
                "participant of any verb — nothing carries it")

    # 5. predicative clauses: a further unary of a referent, a unary of a
    #    referent of an outer box, and facts about constants
    for p in sorted(predicatives, key=lambda p: not v.is_ref(p.args[0])):
        subject = np_use(p.args[0])
        noun = v.lexicon.noun(p.name)
        det = "an" if _vowel_start(noun) else "a"
        clauses.append(f"{subject} is {det} {noun}")
        say(p)

    # 6. equalities and comparatives (every referent is introduced by now)
    for eq in eqs:
        if id(eq) in consumed_eqs:
            continue
        say(eq)
        left, right = eq.a, eq.b
        if not v.is_ref(left) and v.is_ref(right):
            left, right = right, left   # values read best on the right
        right_text = (np_use(right) if v.is_ref(right)
                      else v.constant_value(right))
        clauses.append(f"{np_use(left)} is {right_text}")
    for p in comparatives:
        clauses.append(f"{np_use(p.args[0])} is "
                       f"{v.lexicon.comparative(p.name)} than "
                       f"{np_use(p.args[1])}")
        say(p)

    # 7. complex conditions
    for cond in complexes:
        if id(cond) in said:
            continue
        clauses.append(_complex_clause(cond, v, env, depth))
        say(cond)

    if not clauses:
        raise AceVerbalizationError(
            "drs_to_ace: the box has no conditions to verbalize")
    for cond in box.conditions:
        if id(cond) not in said:
            raise AceVerbalizationError(
                f"drs_to_ace: {cond.to_box_notation()} found no place in the text")
    return tuple(clauses)


def _each_of_clause(g: str, np: _Np, v: _Verbalizer) -> str:
    """"each of John and Mary waits" — the duplex consequent as one clause
    whose subject is the spoken member list. The distributed box must hold
    exactly one verb over the member variable (plus event-anchored
    modifiers with constant objects) — anything else is refused."""
    dup_var = _membership_duplex(np.duplex, g)
    cons = np.duplex.consequent
    cons_events = [r for r in cons.referents if _is_event(r)]
    if len(cons_events) != 1 or len(cons.referents) != 1:
        raise AceVerbalizationError(
            f"drs_to_ace: each-of group {g!r}: the distributed box must "
            "declare exactly the verb's event")
    event = cons_events[0]
    if not all(isinstance(c, Pred) and c.args and c.args[0] == event
               for c in cons.conditions):
        raise AceVerbalizationError(
            f"drs_to_ace: each-of group {g!r}: the distributed box holds "
            "conditions beside its verb — not in the measured fragment")
    ordered = list(cons.conditions)
    verb = next((p for p in ordered if len(p.args) >= 2), None)
    if verb is None or verb.args[1] != dup_var:
        raise AceVerbalizationError(
            f"drs_to_ace: each-of group {g!r}: the distributed verb must "
            "take the member variable as its subject")
    words = ["each of",
             " and ".join(v.constant_np(m) for m in np.members),
             v.lexicon.verb(verb.name, len(verb.args) - 1, plural=False)]
    objects = list(verb.args[2:])
    if objects:
        words.append(v.constant_np(objects[0]))
    if len(objects) == 2:
        words += ["to", v.constant_np(objects[1])]
    for m in ordered:
        if m is verb:
            continue
        if len(m.args) == 1:
            words.append(v.lexicon.adverb(m.name))
        elif len(m.args) == 2:
            words += [v.lexicon.preposition(m.name),
                      v.constant_np(m.args[1])]
        else:
            raise AceVerbalizationError(
                f"drs_to_ace: each-of group {g!r}: modifier shape not in "
                "the measured fragment")
    np.introduced = True
    return " ".join(words)


def _complex_clause(cond: Condition, v: _Verbalizer, env: Dict[str, _Np],
                    depth: int) -> _Clause:
    """One embedded box structure as ONE clause. Scope handling probed:
    an if-then SHARES one env copy between antecedent and consequent (the
    antecedent's referents stay visible after "then"), or-branches and
    negations are islands and get their own copies."""
    if depth > 1:
        raise AceVerbalizationError(
            "drs_to_ace: complex conditions nested deeper than the probed "
            "fragment (one embedded level)")
    if isinstance(cond, Neg):
        return _Not(_box_clauses(cond.drs, v, dict(env), depth + 1))
    if isinstance(cond, Impl):
        shared = dict(env)
        ante = _box_clauses(cond.antecedent, v, shared, depth + 1)
        return _If(ante, _box_clauses(cond.consequent, v, shared, depth + 1))
    if isinstance(cond, Or):
        return _Either(_box_clauses(cond.left, v, dict(env), depth + 1),
                       _box_clauses(cond.right, v, dict(env), depth + 1))
    raise AceVerbalizationError(
        f"drs_to_ace: condition {type(cond).__name__} is not verbalizable")


def formula_to_ace(formula) -> AceText:
    """Is this FORMULA expressible as ACE? Convert it — or refuse by name.

    Two refusal-checked steps: :func:`unicode_logic_kit.drt.fol_to_drs`
    rebuilds the DRS the formula is the standard translation of (raising
    :class:`~unicode_logic_kit.drt.FolToDrsError` for anything outside that
    image — modality, bare universals, formula-level counting, function
    terms), then :func:`drs_to_ace` verbalizes it (raising
    :class:`AceVerbalizationError` for DRSs outside the probed ACE
    fragment). So the two exceptions ARE the expressibility verdict, each
    naming what exactly does not fit. The live self-check for the result
    is ``ace_round_trip(fol_to_drs(formula))``.
    """
    from ..drt.reverse import fol_to_drs

    _refuse_truth_constants(formula, "formula_to_ace")
    return drs_to_ace(fol_to_drs(formula))


# ---------------------------------------------------------------------------
# The self-check loop
# ---------------------------------------------------------------------------

def ace_round_trip(drs: DRS, *, timeout: float = 30.0) -> AceRoundTrip:
    """DRS → ACE → APE → DRS, judged by Z3 — the machine self-check.

    The two formulas have to be equivalent as they stand, over the same symbols: a
    predicate or constant that came back under another name is a difference.

    Needs a live APE (:func:`~unicode_logic_kit.ace.runner.ape_available`).
    Raises :class:`AceVerbalizationError` when the DRS is outside the
    verbalizable fragment, and propagates the mapping's own errors if the
    produced text comes back unmappable (which would be a generator bug —
    the tests keep that set empty over the whole mappable corpus).
    """
    from ..eval.equivalence import equivalent

    verbal = drs_to_ace(drs)
    back = ace_to_drs(verbal.text, ulex=verbal.ulex or None, timeout=timeout)
    ours = drs_to_fol(drs)
    theirs = drs_to_fol(back)
    result = equivalent(ours, theirs, method="solver")
    detail = "" if result.equivalent else (
        f"forward: {ours.to_unicode_str()}  back: {theirs.to_unicode_str()}")
    return AceRoundTrip(verbalization=verbal, back=back,
                        equivalent=bool(result.equivalent), detail=detail)


# ---------------------------------------------------------------------------
# ACE-7: modal/deontic formulas → ACE text
# ---------------------------------------------------------------------------

def _modal_referents_shell(modal) -> DRS:
    """A referents-only synthetic DRS, purely to seed :class:`_Verbalizer`'s
    declared-referent set the same way :func:`drs_to_ace` does — the modal
    wrapper itself is not a DRS (see :mod:`unicode_logic_kit.ace.reverse_modal`),
    but every referent it carries was already checked for global uniqueness
    by the ``fol_to_drs`` call(s) that built it, so combining them here is
    safe."""
    if isinstance(modal, ModalBox):
        refs = _all_referents(modal.drs)
    else:
        assert isinstance(modal, ModalImpl)
        refs = _all_referents(modal.antecedent) | _all_referents(modal.consequent)
    return DRS(tuple(sorted(refs)), ())


def _one_clause(box: DRS, clauses: Tuple[_Clause, ...], where: str) -> _Clause:
    """The only shape measured live under a modal auxiliary: the box's sole
    clause must be the EVENT-ANCHORED verb clause the modality actually
    attaches to. ``modality`` only ever reaches the text through
    :func:`verb_clause`'s own words list (see ``_box_clauses``'s docstring)
    — a box whose single clause instead comes from the "there is a NOUN"
    introduction, the predicative-constant path ("X is a NOUN"), a bare
    equality or a comparative would pass a naive ``len(clauses) == 1`` count
    while silently DROPPING the modal auxiliary from the text (found live:
    ``□Man(john)`` -> "John is a man.", no "must"). Since ``verb_clause`` is
    reached only through a box's OWN event referent (assembly step 3 in
    ``_box_clauses``), requiring that referent set to be exactly one event
    is equivalent to requiring the single clause be that verb clause."""
    single_verb_clause = (len(clauses) == 1 and len(box.referents) == 1
                          and _is_event(box.referents[0]))
    if not single_verb_clause:
        raise AceVerbalizationError(
            f"drs_to_ace: a modal box with {len(clauses)} clause(s) {where} "
            "is outside the probed ACE fragment — only a single verb clause "
            "has been measured under a modal auxiliary "
            "('must'/'can'/'should'/'may')")
    return clauses[0]


def modal_drs_to_ace(modal) -> AceText:
    """Verbalize a modal/deontic DRS shell as ACE text (ACE-7).

    ``modal`` is whatever :func:`~unicode_logic_kit.ace.reverse_modal.fol_to_modal_drs`
    returns: a plain classical :class:`~unicode_logic_kit.drt.nodes.DRS`
    (delegated to :func:`drs_to_ace` unchanged), a
    :class:`~unicode_logic_kit.ace.reverse_modal.ModalBox` ("John must
    wait."), or a :class:`~unicode_logic_kit.ace.reverse_modal.ModalImpl`
    ("If there is a man X1 then X1 must wait."). Both modal shapes are
    restricted to a box that renders to EXACTLY ONE clause — the only shape
    measured live under a modal auxiliary; anything else raises
    :class:`AceVerbalizationError` naming the construct, same discipline as
    :func:`drs_to_ace`.
    """
    if isinstance(modal, DRS):
        return drs_to_ace(modal)
    if isinstance(modal, ModalBox):
        v = _Verbalizer(_modal_referents_shell(modal))
        clause = _one_clause(
            modal.drs,
            _box_clauses(modal.drs, v, {}, depth=0, modality=modal.modality),
            "under its modality")
        return AceText(text=_sentence(clause), ulex=v.lexicon.text())
    if isinstance(modal, ModalImpl):
        v = _Verbalizer(_modal_referents_shell(modal))
        shared: Dict[str, _Np] = {}
        ante = _box_clauses(modal.antecedent, v, shared, depth=1)
        cons = _one_clause(
            modal.consequent,
            _box_clauses(modal.consequent, v, shared, depth=1,
                        modality=modal.modality),
            "in a duplex consequent")
        return AceText(text=_sentence(_If(ante, (cons,))), ulex=v.lexicon.text())
    raise TypeError(
        f"modal_drs_to_ace: expected a DRS/ModalBox/ModalImpl, got "
        f"{type(modal).__name__}")


def modal_formula_to_ace(formula) -> AceText:
    """Is this modal/deontic FORMULA expressible as ACE? Convert it — or
    refuse by name (ACE-7's :func:`formula_to_ace` counterpart).

    Two refusal-checked steps, mirroring :func:`formula_to_ace` exactly:
    :func:`~unicode_logic_kit.ace.reverse_modal.fol_to_modal_drs` rebuilds the
    DRS (or modal DRS shell) the formula is the standard translation of
    (raising :class:`~unicode_logic_kit.drt.reverse.FolToDrsError` for
    anything outside that image — including a modal placement neither of
    the two probed shapes covers), then :func:`modal_drs_to_ace` verbalizes
    it (raising :class:`AceVerbalizationError` for a modal box outside the
    single-clause fragment). The live self-check is
    :func:`modal_ace_round_trip`.
    """
    from .reverse_modal import fol_to_modal_drs

    _refuse_truth_constants(formula, "modal_formula_to_ace")
    return modal_drs_to_ace(fol_to_modal_drs(formula))


@dataclass(frozen=True)
class ModalAceRoundTrip:
    """One closed (or failed) loop for the modal route: formula → ACE →
    APE → formula, judged by :func:`~unicode_logic_kit.eval.equivalence.equivalent`
    with ``method="solver"``, so over the same symbols (NOT raw Z3 directly —
    a modal ``Node``'s own ``to_z3`` refuses by design; ``equivalent`` already
    routes a modal pair through ``modal_decide``/``qml_equivalent``, see that
    module)."""

    verbalization: AceText
    back: "unicode_logic_kit.ace.AceFormula"
    equivalent: bool
    detail: str = ""


def modal_ace_round_trip(formula, *, timeout: float = 30.0) -> ModalAceRoundTrip:
    """Formula → ACE → APE → formula, judged by
    :func:`~unicode_logic_kit.eval.equivalence.equivalent` — the modal
    counterpart of :func:`ace_round_trip`.

    Needs a live APE (:func:`~unicode_logic_kit.ace.runner.ape_available`).
    Raises :class:`~unicode_logic_kit.drt.reverse.FolToDrsError` or
    :class:`AceVerbalizationError` when ``formula`` is outside the
    verbalizable fragment (see :func:`modal_formula_to_ace`), and
    propagates :func:`~unicode_logic_kit.ace.translate.ace_to_formula`'s own
    errors if the produced text comes back unmappable on the backward leg
    (a generator bug — the tests keep that set empty over the probed
    corpus).
    """
    from ..eval.equivalence import equivalent
    from .translate import ace_to_formula

    verbal = modal_formula_to_ace(formula)
    back = ace_to_formula(verbal.text, ulex=verbal.ulex or None,
                          timeout=timeout)
    result = equivalent(formula, back.formula, method="solver")
    detail = "" if result.equivalent else (
        f"forward: {formula.to_unicode_str()}  "
        f"back: {back.formula.to_unicode_str()}")
    return ModalAceRoundTrip(verbalization=verbal, back=back,
                             equivalent=bool(result.equivalent), detail=detail)
