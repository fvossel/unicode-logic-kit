"""Read APE's DRS term into a faithful 1:1 object model — no interpretation.

APE prints its Discourse Representation Structure as one Prolog term::

    drs([A,B],[object(A,man,countable,na,eq,1)-1/2,predicate(B,wait,A)-1/3])

This module parses exactly that surface into frozen dataclasses and does
NOTHING else: no renaming, no dropping, no semantic choices. Interpretation —
which conditions the kit can carry, and as what — is
:mod:`unicode_logic_kit.ace.mapping`'s job, and keeping the two apart is what
makes the mapping's per-condition coverage report trustworthy: every condition
APE emitted is HERE, so a condition the report does not mention cannot exist.

The shape inventory below is measured, not copied from documentation — every
form appears in ``tests/fixtures/ape_5f4d535_corpus_v1.json``, recorded from
APE at the pinned commit over the kit's own 55-sentence corpus:

- atomic conditions ``functor(args)-S/T`` with a sentence/token index
  (``-1/2``; implicit conditions carry ``-1/''`` — an EMPTY token). Functors
  seen: ``object/6``, ``predicate/3..5``, ``property/3..4``, ``relation/3``,
  ``modifier_adv/3``, ``modifier_pp/3``, ``has_part/2``, ``query/2``,
  ``formula/3``.
- complex conditions, none of which carry an index: ``-(drs)`` negation,
  ``~(drs)`` negation as failure, ``=>(drs,drs)`` the duplex condition,
  ``v(drs,drs)`` disjunction, the four modal boxes ``must/can/should/may
  (drs)``, ``question(drs)``, ``command(drs)``.
- a plain Prolog LIST of conditions as itself a condition — APE's grouping
  for ``exactly``/``at most`` cardinalities (the group carries the maximality
  reading jointly, which is why it is not just conjunction and why
  :mod:`.mapping` refuses it until the Count route exists).
- terms: variables (``A``), lowercase atoms (``man``, ``eq``, ``na``,
  ``who``, ``comp_than``), integers (bare, as in ``eq,1``), and the wrapped
  values ``named('John')``, ``int(30)``, ``real(...)``, ``string('Johnny')``,
  ``expr(+,int(1),int(2))`` (arithmetic, nesting).

The lexical rules are Prolog's, for reading and for ``render()`` alike: a word
that starts with an uppercase letter or ``_`` is a variable and one that starts
with any other letter an atom, whatever the alphabet (``café``); every other
atom that is not made of symbol characters stands in quotes (``'5-ring'``,
``'fond-of'``, ``'it\\'s'``), with a backslash before a quote, a backslash or a
control character; a float may carry an exponent (``1.0e-5``). The elements of
a list or an argument list are separated by exactly one comma, so a token
sequence that is none of these is refused and never read as several arguments.

The parser is a hand-written tokenizer + recursive descent over THIS
inventory, generic enough that an unseen functor still parses (into
:class:`AceAtom` / :class:`AceTermApp`) rather than crashing — it becomes the
mapping layer's "not in the measured corpus" report row instead. A text that
is not even a well-formed term (truncated output, a changed APE) raises
:class:`AceDrsUnreadError` with position and context.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, replace
from decimal import Decimal
from typing import Any, Callable, List, Optional, Tuple, Union

from ..fol._fol_nodes import _numeral_from_text
from .runner import AceError

__all__ = [
    "parse_ape_drs", "AceDrsUnreadError",
    "AceDrs", "AceVar", "AceNamed", "AceInt", "AceReal", "AceString",
    "AceExpr", "AceTermApp",
    "AceAtom", "AceNeg", "AceNaf", "AceImpl", "AceOr", "AceModal",
    "AceQuestion", "AceCommand", "AceCondList",
]


class AceDrsUnreadError(AceError):
    """APE's DRS text is not a term this reader understands — either not a
    well-formed Prolog term at all, or a structure outside every shape in
    the measured inventory (see the module docstring)."""


# ---------------------------------------------------------------------------
# Atoms and floats, written and read by Prolog's rules
# ---------------------------------------------------------------------------

_SYMBOL_ATOM = re.compile(r"[-+*/\\^<>=~:.?@#&$]+")

#: The characters a quoted atom writes with a backslash and a letter.
_ESCAPES = {"n": "\n", "t": "\t", "r": "\r", "a": "\a", "b": "\b", "f": "\f",
            "v": "\v", "e": "\x1b", "s": " ", "\\": "\\", "'": "'",
            '"': '"', "`": "`"}
_ESCAPED = {char: letter for letter, char in _ESCAPES.items() if letter not in "s\"`"}

_ESCAPE = re.compile(
    r"''|\\(?:x([0-9a-fA-F]+)\\|([0-7]+)\\|u([0-9a-fA-F]{4})|U([0-9a-fA-F]{8})|(\n)|(.))",
    re.DOTALL)


def _is_atom_word(text: str) -> bool:
    """True iff ``text`` is an atom that needs no quotes because it is a word."""
    return (re.fullmatch(r"\w+", text) is not None and text[0].isalpha()
            and not text[0].isupper() and not text[0].istitle())


def _atom_text(name: str) -> str:
    """The atom ``name`` as Prolog writes it: bare where that reads back, else quoted."""
    if _is_atom_word(name) or (_SYMBOL_ATOM.fullmatch(name) and name != "."
                               and not name.startswith("/*")):
        return name
    quoted = []
    for char in name:
        if char in _ESCAPED:
            quoted.append("\\" + _ESCAPED[char])
        elif ord(char) < 32 or ord(char) == 127:
            quoted.append(f"\\x{ord(char):x}\\")
        else:
            quoted.append(char)
    return "'" + "".join(quoted) + "'"


def _unquote(quoted: str) -> str:
    """The atom a quoted token names: quotes off, escape sequences undone."""
    def char(match) -> str:
        if match.group() == "''":
            return "'"
        hexadecimal, octal, short, long, newline, letter = match.groups()
        code = hexadecimal or short or long
        if code is not None or octal is not None:
            number = int(code, 16) if code is not None else int(octal, 8)
            if number <= 0x10FFFF:
                return chr(number)
        elif newline is not None:
            return ""                    # a continuation line
        elif letter in _ESCAPES:
            return _ESCAPES[letter]
        raise AceDrsUnreadError(
            f"DRS reader: {match.group()!r} in {quoted!r} is no escape "
            "sequence of a quoted atom")
    return _ESCAPE.sub(char, quoted[1:-1])


def _real_text(value: Union[int, float]) -> str:
    """The number of a ``real(...)`` as APE writes it (``1.0e-5``, never ``1e-05``)."""
    text = str(value)
    if "e" not in text:
        return text
    mantissa, exponent = text.split("e")
    return f"{mantissa if '.' in mantissa else mantissa + '.0'}e{int(exponent)}"


# ---------------------------------------------------------------------------
# Terms
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AceVar:
    """A discourse referent as APE names it (``A``, ``B``, …). Kept verbatim;
    the kit-side renaming is the mapping layer's concern."""

    name: str

    def render(self) -> str:
        return self.name


@dataclass(frozen=True)
class AceNamed:
    """``named('John')`` — a proper name."""

    name: str

    def render(self) -> str:
        return f"named({_atom_text(self.name)})"


@dataclass(frozen=True)
class AceInt:
    value: int

    def render(self) -> str:
        return f"int({self.value})"


@dataclass(frozen=True)
class AceReal:
    """``real(3.14)`` — a decimal value, read exactly or refused.

    A ``float`` when a float holds the numeral exactly, the ``int`` itself when only an integer
    does (``real(100000000000000000000000.0)`` is ``10**23``, which no float is). A decimal of
    more than 15 significant digits is refused by the reader with :class:`AceDrsUnreadError`: two
    different decimals of that length can be one float, and a numeral is identified by its value.
    """

    value: Union[int, float]

    def render(self) -> str:
        return f"real({_real_text(self.value)})"


@dataclass(frozen=True)
class AceString:
    value: str

    def render(self) -> str:
        return f"string({_atom_text(self.value)})"


@dataclass(frozen=True)
class AceExpr:
    """``expr(+, int(1), int(2))`` — an arithmetic expression term."""

    op: str
    left: "AceTerm"
    right: "AceTerm"

    def render(self) -> str:
        return f"expr({_atom_text(self.op)},{_render(self.left)},{_render(self.right)})"


@dataclass(frozen=True)
class AceTermApp:
    """A functored term outside the known wrappers — kept verbatim so an APE
    novelty surfaces in the coverage report instead of crashing the reader."""

    functor: str
    args: Tuple["AceTerm", ...]

    def render(self) -> str:
        return f"{_atom_text(self.functor)}({','.join(_render(a) for a in self.args)})"


#: A term: a referent, a bare atom (str) or number, or one of the wrapped values.
AceTerm = Union[AceVar, str, int, float, AceNamed, AceInt, AceReal, AceString,
                AceExpr, AceTermApp]


def _render(term: AceTerm) -> str:
    if isinstance(term, str):
        return _atom_text(term)
    if isinstance(term, (int, float)):
        return _real_text(term)
    return term.render()


# ---------------------------------------------------------------------------
# Conditions
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AceAtom:
    """An atomic condition: ``functor(args)`` plus its sentence/token index.

    ``token`` is ``None`` for implicit conditions (APE prints ``-1/''`` for
    e.g. the group-membership ``has_part`` facts a coordination introduces).
    """

    functor: str
    args: Tuple[AceTerm, ...]
    sentence: Optional[int] = None
    token: Optional[int] = None

    def render(self) -> str:
        body = f"{_atom_text(self.functor)}({','.join(_render(a) for a in self.args)})"
        if self.sentence is None:
            return body
        tok = self.token if self.token is not None else "''"
        return f"{body}-{self.sentence}/{tok}"


@dataclass(frozen=True)
class AceNeg:
    """``-(drs)`` — classical negation of a sub-box."""

    drs: "AceDrs"

    def render(self) -> str:
        return f"-({self.drs.render()})"


@dataclass(frozen=True)
class AceNaf:
    """``~(drs)`` — negation as failure ("it is not provable that")."""

    drs: "AceDrs"

    def render(self) -> str:
        return f"~({self.drs.render()})"


@dataclass(frozen=True)
class AceImpl:
    """``=>(drs,drs)`` — the duplex condition (every/no/if-then/each-of)."""

    antecedent: "AceDrs"
    consequent: "AceDrs"

    def render(self) -> str:
        return f"=>({self.antecedent.render()},{self.consequent.render()})"


@dataclass(frozen=True)
class AceOr:
    """``v(drs,drs)`` — disjunction of two sub-boxes."""

    left: "AceDrs"
    right: "AceDrs"

    def render(self) -> str:
        return f"v({self.left.render()},{self.right.render()})"


@dataclass(frozen=True)
class AceModal:
    """``must/can/should/may (drs)`` — one of ACE's four modal boxes."""

    modality: str
    drs: "AceDrs"

    def render(self) -> str:
        return f"{self.modality}({self.drs.render()})"


@dataclass(frozen=True)
class AceQuestion:
    """``question(drs)`` — an interrogative sentence's box."""

    drs: "AceDrs"

    def render(self) -> str:
        return f"question({self.drs.render()})"


@dataclass(frozen=True)
class AceCommand:
    """``command(drs)`` — an imperative sentence's box."""

    drs: "AceDrs"

    def render(self) -> str:
        return f"command({self.drs.render()})"


@dataclass(frozen=True)
class AceCondList:
    """A LIST of conditions as itself a condition — APE's joint grouping for
    ``exactly``/``at most`` cardinalities (see the module docstring)."""

    conditions: Tuple["AceCondition", ...]

    def render(self) -> str:
        return "[" + ",".join(c.render() for c in self.conditions) + "]"


AceCondition = Union[AceAtom, AceNeg, AceNaf, AceImpl, AceOr, AceModal,
                     AceQuestion, AceCommand, AceCondList]

#: Complex-condition functors, mapped to their dataclass. ``v`` is a plain
#: atom name in Prolog, so classification happens AFTER a generic parse: an
#: application is complex iff its functor is listed here AND every argument
#: is a DRS — ``v(A,B)`` with referent args would stay an ordinary AceAtom.
_COMPLEX = {
    "-": (AceNeg, 1), "~": (AceNaf, 1), "=>": (AceImpl, 2), "v": (AceOr, 2),
    "question": (AceQuestion, 1), "command": (AceCommand, 1),
    "must": (AceModal, 1), "can": (AceModal, 1), "should": (AceModal, 1),
    "may": (AceModal, 1),
}


@dataclass(frozen=True)
class AceDrs:
    """One box: declared referents plus conditions, verbatim from APE."""

    referents: Tuple[AceVar, ...]
    conditions: Tuple[AceCondition, ...]

    def render(self) -> str:
        refs = ",".join(v.name for v in self.referents)
        conds = ",".join(c.render() for c in self.conditions)
        return f"drs([{refs}],[{conds}])"

    def walk_conditions(self):
        """Every condition in the tree, pre-order — sub-boxes AND the inner
        conditions of a list condition included (a list's members are
        conditions in their own right; skipping them made the renamer's
        event detection blind to ``exactly``/``at most`` scopes)."""
        for cond in self.conditions:
            yield from _walk_condition(cond)

    def walk_boxes(self):
        """Every box in the tree, pre-order, this one first."""
        yield self
        for cond in self.conditions:
            for sub in _sub_boxes(cond):
                yield from sub.walk_boxes()


def hoist_shared_referents(drs: AceDrs) -> AceDrs:
    """``drs`` with every referent declared where all its uses can see it.

    In APE's ``v(D1,D2)`` the referents of ``D1`` are accessible in ``D2``: "A man waits or
    he sleeps." is ``v(drs([A,B],[…man A…]), drs([C],[predicate(C,sleep,A)]))``. In a classical
    DRS, and in a formula ``∃A … ∨ …``, they are not, so a referent of ``D1`` that ``D2``
    mentions is declared by the box around the disjunction instead. That is Attempto's own
    reading (``∃A ∃B ((man(A) ∧ …) ∨ ∃C …)`` in its TPTP), and moving the declaration
    changes nothing else: APE names every referent once, so ``A`` occurs nowhere outside the
    disjunction, and ``∃A (K ∧ (D1 ∨ D2))`` is ``K ∧ ∃A (D1 ∨ D2)``.
    """
    moved: List[AceVar] = []

    def condition(cond: "AceCondition") -> "AceCondition":
        if isinstance(cond, AceOr):
            left, right = hoist_shared_referents(cond.left), hoist_shared_referents(cond.right)
            used = variables_of(right)
            shared = tuple(r for r in left.referents if r.name in used)
            moved.extend(shared)
            return AceOr(AceDrs(tuple(r for r in left.referents if r not in shared),
                                left.conditions), right)
        if isinstance(cond, AceCondList):
            return AceCondList(tuple(condition(c) for c in cond.conditions))
        if isinstance(cond, AceImpl):
            return AceImpl(hoist_shared_referents(cond.antecedent),
                           hoist_shared_referents(cond.consequent))
        if isinstance(cond, (AceNeg, AceNaf, AceModal, AceQuestion, AceCommand)):
            return replace(cond, drs=hoist_shared_referents(cond.drs))
        return cond

    conditions = tuple(condition(c) for c in drs.conditions)
    return AceDrs(drs.referents + tuple(moved), conditions)


def variables_of(part) -> set:
    """The names of the APE variables anywhere in a term, a condition or a box."""
    if isinstance(part, AceVar):
        return {part.name}
    parts: Tuple[Any, ...]
    if isinstance(part, AceDrs):
        parts = part.referents + part.conditions
    elif isinstance(part, AceExpr):
        parts = (part.left, part.right)
    elif isinstance(part, (AceAtom, AceTermApp)):
        parts = part.args
    elif isinstance(part, AceCondList):
        parts = part.conditions
    else:
        parts = tuple(_sub_boxes(part))
    return {name for p in parts for name in variables_of(p)}


def _walk_condition(cond: "AceCondition"):
    yield cond
    if isinstance(cond, AceCondList):
        for inner in cond.conditions:
            yield from _walk_condition(inner)
    else:
        for sub in _sub_boxes(cond):
            yield from sub.walk_conditions()


def _sub_boxes(cond: AceCondition):
    if isinstance(cond, (AceNeg, AceNaf, AceModal, AceQuestion, AceCommand)):
        yield cond.drs
    elif isinstance(cond, AceImpl):
        yield cond.antecedent
        yield cond.consequent
    elif isinstance(cond, AceOr):
        yield cond.left
        yield cond.right
    elif isinstance(cond, AceCondList):
        for inner in cond.conditions:
            yield from _sub_boxes(inner)


# ---------------------------------------------------------------------------
# Tokenizer + recursive descent
# ---------------------------------------------------------------------------

#: A quoted atom. ``\x41\`` and ``\101\`` end in a backslash of their own, which does not
#: escape the quote after it.
_QUOTED = r"'(?:[^'\\]|\\x[0-9a-fA-F]+\\|\\[0-7]+\\|\\.|'')*'"

_TOKEN = re.compile(r"""
    (?P<ws>\s+)
  | (?P<real>[0-9]+\.[0-9]+(?:[eE][-+]?[0-9]+)?)
  | (?P<int>[0-9]+)
  | (?P<word>[^\W\d]\w*)
  | (?P<quoted>""" + _QUOTED + r""")
  | (?P<symbol>[-+*/\\^<>=~:.?@\#&$]+)
  | (?P<punct>[()\[\],|])
""", re.VERBOSE | re.DOTALL)


#: No float has a larger decimal exponent (nor, negated, a smaller one); a text with one is
#: refused before its digits are written out.
_LARGEST_EXPONENT = 400


def _tokenize(text: str) -> List[Tuple[str, str, int]]:
    tokens: List[Tuple[str, str, int]] = []
    pos = 0
    while pos < len(text):
        match = _TOKEN.match(text, pos)
        # `\w` also holds for ² and the like, which start no word (and are no digits)
        kind = match.lastgroup if match is not None else None
        if match is None or kind is None or (
                kind == "word" and not (text[pos].isalpha() or text[pos] == "_")):
            raise AceDrsUnreadError(
                f"DRS reader: unexpected character {text[pos]!r} at offset "
                f"{pos} in {text[max(0, pos - 30):pos + 30]!r}")
        if kind == "word":
            kind = "atom" if _is_atom_word(match.group()) else "var"
        if kind != "ws":
            tokens.append((kind, match.group(), pos))
        pos = match.end()
    tokens.append(("end", "", pos))
    return tokens


class _Parser:
    def __init__(self, text: str):
        self.text = text
        self.tokens = _tokenize(text)
        self.i = 0

    # -- token plumbing ----------------------------------------------------
    def peek(self, ahead: int = 0) -> Tuple[str, str]:
        kind, value, _ = self.tokens[min(self.i + ahead, len(self.tokens) - 1)]
        return kind, value

    def take(self, kind: Optional[str] = None, value: Optional[str] = None):
        actual_kind, actual_value, pos = self.tokens[self.i]
        if ((kind is not None and actual_kind != kind)
                or (value is not None and actual_value != value)):
            want = value if value is not None else kind
            raise AceDrsUnreadError(
                f"DRS reader: expected {want!r}, found {actual_value!r} at "
                f"offset {pos} in {self.text[max(0, pos - 30):pos + 30]!r}")
        self.i += 1
        return actual_value

    # -- grammar -----------------------------------------------------------
    def parse(self) -> AceDrs:
        drs = self.drs()
        self.take("end")
        return drs

    def separated(self, element: Callable[[], object], opening: str, closing: str) -> List:
        """``opening element , element , … closing``: one comma between two elements,
        none before the first and none after the last."""
        self.take("punct", opening)
        elements: List = []
        if self.peek() != ("punct", closing):
            elements.append(element())
            while self.peek() == ("punct", ","):
                self.take()
                elements.append(element())
        self.take("punct", closing)
        return elements

    def drs(self) -> AceDrs:
        self.take("atom", "drs")
        self.take("punct", "(")
        referents = self.separated(lambda: AceVar(self.take("var")), "[", "]")
        self.take("punct", ",")
        conditions = self.condition_list()
        self.take("punct", ")")
        return AceDrs(tuple(referents), tuple(conditions))

    def condition_list(self) -> List[AceCondition]:
        return self.separated(self.condition, "[", "]")

    def condition(self) -> AceCondition:
        kind, value = self.peek()
        if (kind, value) == ("punct", "["):
            return AceCondList(tuple(self.condition_list()))
        if kind in ("atom", "symbol", "quoted") and self.peek(1) == ("punct", "("):
            functor = self.take()
            if kind == "quoted":
                functor = _unquote(functor)
            args = self.application_args()
            complex_entry = _COMPLEX.get(functor)
            if (complex_entry is not None
                    and len(args) == complex_entry[1]
                    and all(isinstance(a, AceDrs) for a in args)):
                cls = complex_entry[0]
                if cls is AceModal:
                    return AceModal(functor, *args)
                return cls(*args)
            atom_args = tuple(a for a in args)
            sentence, token = self.optional_index()
            return AceAtom(functor, atom_args, sentence, token)
        raise AceDrsUnreadError(
            f"DRS reader: a condition cannot start with {value!r} "
            f"(offset {self.tokens[self.i][2]})")

    def application_args(self) -> List:
        """The argument list of ``functor(...)`` — each argument is a term,
        or a whole sub-``drs`` for the complex conditions."""
        def argument():
            if self.peek() == ("atom", "drs") and self.peek(1) == ("punct", "("):
                return self.drs()
            return self.term()
        return self.separated(argument, "(", ")")

    def optional_index(self) -> Tuple[Optional[int], Optional[int]]:
        """``-S/T`` after an atomic condition; ``T`` may be ``''``."""
        if self.peek() != ("symbol", "-"):
            return None, None
        kind, _ = self.peek(1)
        if kind != "int":
            return None, None
        self.take("symbol", "-")
        sentence = int(self.take("int"))
        self.take("symbol", "/")
        kind, _ = self.peek()
        if kind == "int":
            return sentence, int(self.take("int"))
        quoted = self.take("quoted")
        if quoted != "''":
            raise AceDrsUnreadError(
                f"DRS reader: expected an integer or '' as token index, "
                f"found {quoted!r}")
        return sentence, None

    def real(self, text: str) -> Union[int, float]:
        """The value of the decimal ``text``, read exactly or refused by name.

        The rule of every numeral reader of the kit: a whole value is an ``int`` of its digits, any
        other decimal is the float it spells when it has at most 15 significant digits, and a
        longer one is refused, because two different decimals of that length can be one float and
        a numeral is identified by its value. A decimal with an exponent is written out first
        (``1.0e-5`` is ``0.000010``), so that its digits are counted like those of any other.

        Raises:
            AceDrsUnreadError: the text is a decimal that no float holds exactly.
        """
        try:
            mantissa, _, exponent = text.lower().partition("e")
            if abs(int(exponent or 0)) > _LARGEST_EXPONENT:
                raise ValueError("its exponent is larger than that of any float")
            return _numeral_from_text(format(Decimal(text), "f") if exponent else mantissa)
        except ValueError as exc:
            raise AceDrsUnreadError(f"DRS reader: the real {text} is not read: {exc}") from None

    def term(self) -> AceTerm:
        kind, value = self.peek()
        if kind == "var":
            self.take()
            return AceVar(value)
        if kind == "int":
            self.take()
            return int(value)
        if kind == "real":
            self.take()
            return self.real(value)
        if kind == "quoted":
            self.take()
            if self.peek() == ("punct", "("):
                return AceTermApp(_unquote(value), tuple(self.application_args()))
            return _unquote(value)
        if kind == "symbol":
            # `-` directly before a number is a sign; any symbol is
            # otherwise a bare symbolic atom (the operator argument of
            # ``expr(+,...)`` / ``formula(...,=,...)``).
            if value == "-" and self.peek(1)[0] in ("int", "real"):
                self.take()
                num_kind, num_value = self.peek()
                self.take()
                return (-int(num_value) if num_kind == "int"
                        else -self.real(num_value))
            self.take()
            return value
        if kind == "atom":
            self.take()
            if self.peek() == ("punct", "("):
                args = self.application_args()
                return _wrap_term(value, args, self.text)
            return value
        raise AceDrsUnreadError(
            f"DRS reader: a term cannot start with {value!r} "
            f"(offset {self.tokens[self.i][2]})")


def _real_value(number: Union[int, float]) -> Union[int, float]:
    """``number`` as the float that holds it exactly, else as the ``int`` itself (never a float that is another number)."""
    if isinstance(number, float):
        return number
    try:
        as_float = float(number)
    except OverflowError:
        return number
    return as_float if as_float == number else number


def _wrap_term(functor: str, args: List, text: str) -> AceTerm:
    """Specialize the wrapped-value terms; keep everything else verbatim."""
    if functor == "named" and len(args) == 1 and isinstance(args[0], str):
        return AceNamed(args[0])
    if functor == "int" and len(args) == 1 and isinstance(args[0], int):
        return AceInt(args[0])
    if functor == "real" and len(args) == 1 and isinstance(args[0], (int, float)):
        return AceReal(_real_value(args[0]))
    if functor == "string" and len(args) == 1 and isinstance(args[0], str):
        return AceString(args[0])
    if functor == "expr" and len(args) == 3 and isinstance(args[0], str):
        return AceExpr(args[0], args[1], args[2])
    return AceTermApp(functor, tuple(args))


def parse_ape_drs(text: str) -> AceDrs:
    """APE's printed DRS term → the 1:1 object model (see module docstring).

    Raises :class:`AceDrsUnreadError` with offset and context on anything
    that is not a well-formed term of the measured inventory.
    """
    return _Parser(text.strip()).parse()
