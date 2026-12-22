"""Prolog / Datalog clauses -> kit AST.

The missing leg of the importer family (TPTP, Prover9, SMT-LIB, LaTeX, CASL).
Its immediate use is reading back what a rule learner (an ILP system such as
Popper or Aleph, or a hand-written Prolog program) produced, so the result can
be checked against a structure, proved with, exported to TPTP, or compared
against a reference formula — instead of being eyeballed.

**Two readings, and the caller must choose.** A definite clause

    amide(A) :- carbon(C), nitrogen(N), single_bond(C, N), in(A, C).

says two different things depending on what you want from it:

``mode="clause"`` (default) — the standard logical reading of the clause:
every variable universally quantified over the whole implication,

    ∀a ∀c ∀n (Carbon(c) ∧ Nitrogen(n) ∧ Single_bond(c, n) ∧ In(a, c) → Amide(a))

``mode="body"`` — only the CONDITION, with the variables that occur solely in
the body existentially closed and the head's own variables left free:

    ∃c ∃n (Carbon(c) ∧ Nitrogen(n) ∧ Single_bond(c, n) ∧ In(a, c))

That second form is what a *class definition* is: the property a thing must
have, ready to model-check against one structure. The two are not the same
formula and this module will not guess which you meant — the same discipline
:func:`unicode_logic_kit.fol.tptp_repair.repair_tptp_formula` applies to a free
variable it could close two ways.

(Body-only variables are existentially closed in ``"body"`` mode and
universally closed in ``"clause"`` mode, and both are correct: for a variable
occurring only in the antecedent, ``∀x (P(x) → Q)`` and ``(∃x P(x)) → Q`` are
logically equivalent. ``"clause"`` mode emits the prenex form because that is
the shape every prover expects.)

**Negation as failure is not classical negation.** ``\\+ G`` succeeds when
Prolog fails to prove ``G``, which coincides with ``¬G`` only under the closed
world assumption on a stratified program. Reading it as ``¬`` silently would
turn "not derivable here" into "false everywhere", so it is REFUSED unless the
caller opts in with ``negation_as_failure="classical"`` and thereby states
that the assumption holds for their program. ``not(G)`` is ``\\+ G`` and takes the
same route.

A variable that only the negated goal uses is quantified INSIDE the negation:
``\\+ G`` fails as soon as any instance of ``G`` is provable, so
``childless(X) :- person(X), \\+ parent(X, Y).`` has the condition
``Person(x) ∧ ¬∃y Parent(x, y)`` ("a parent of nobody"), not ``∃y ¬Parent(x, y)``. Goals are
called from left to right, with the variables of the head given: a variable that a
positive goal in front of the negation (or the head) uses has its value there and
stays outside. A variable that gets its value only AFTER the negation, or only in one branch
of a ``;`` before it, has no reading that both Prolog and the formula agree on, and the
clause is refused, naming the variable: put the goal that binds it first.

**Prolog's own predicates are not the user's.** ``true`` is ``⊤`` and ``fail`` / ``false``
is ``⊥``; every other built-in (``atom/1``, ``call/N``, ``forall/2``, ``write/1``, ...;
:mod:`unicode_logic_kit.fol._prolog_builtins`) is refused by name, bare or quoted: as a goal
it calls the built-in, and as a head it is a clause the engine rejects. What decides is the
name AND the number of arguments, so ``atom(X, Y)`` is an ordinary predicate.

**Naming is inverted on import**, exactly as in
:mod:`unicode_logic_kit.fol.tptp_input`: Prolog spells a predicate lower-case
and a variable upper-case, the kit does the opposite, so ``carbon(A)`` becomes
``Carbon(a)``. A quoted atom (``'1,2-diacyl'``) keeps its exact characters (an escape such
as ``\\n`` or ``\\x41\\`` stands for the character Prolog reads, and an unknown escape is
refused), which may not be a legal kit token — run
:func:`unicode_logic_kit.fol.sanitize_names` over the result before rendering it
back to text, the same route the TPTP importer documents. A program that uses both ``foo``
and ``'Foo'`` as predicates, and a quoted name the kit gives a meaning (``'+'``,
``'$true'``), are refused by name, as in the TPTP reader
(:mod:`unicode_logic_kit.fol._source_symbols`).

**The accepted fragment**, and nothing beyond it: facts, definite and normal
clauses, bodies joined by ``,`` and ``;``, ``true`` and ``fail``, ``\\+`` and ``not/1``
(opt-in), compound terms, numbers, and the anonymous variable ``_`` (each occurrence a
fresh variable, named like no variable of the clause).
Lists, operators (``is``, ``=..``, arithmetic comparison), the cut ``!``,
if-then ``->`` and the other built-in predicates are REFUSED with a message naming what
was found — a parser that quietly dropped a cut would change what the program means.
"""

import re
from typing import FrozenSet, List, NamedTuple, Optional, Tuple

from ._fol_nodes import _numeral_from_text
from ._prolog_builtins import is_prolog_builtin
from ._source_symbols import SourceSymbols
from ._truth_constants import FALSE, TRUE
from .naming import ParsingError
from .nodes import (
    Node, Variable, Constant, Number, Function, Atom, Not, And, Or, Implies,
    Quantifier, free_variables,
)

__all__ = [
    "PrologParsingError", "parse_prolog_clause", "parse_prolog_program",
    "load_prolog",
]


class PrologParsingError(ParsingError):
    """A Prolog import failure carrying a plain message (subclasses
    :class:`~unicode_logic_kit.fol.naming.ParsingError`, like every other
    importer's error type).

    The base class builds its message from a Lark exception; this importer has
    no Lark parser to hand one, so the constructor is overridden to take the
    message directly — the same shape
    :class:`~unicode_logic_kit.fol.prover9_input.Prover9ParsingError` uses, for
    the same reason.
    """

    def __init__(self, message: str):
        self.args = (message,)

    def __str__(self) -> str:
        return self.args[0]


#: Constructs this module refuses rather than approximates, mapped to the
#: reason. Each would change the meaning of a clause if silently dropped or
#: guessed at, which is the one thing an importer must never do.
_REFUSED = {
    "!": "the cut (!) — a control construct with no truth-conditional reading",
    "->": "if-then (->) — Prolog's is a committed choice, not material "
          "implication, and the two disagree when the condition fails",
    "is": "arithmetic evaluation (is) — a computation, not a relation",
    "=..": "the univ operator (=..) — term reflection has no first-order form",
}

_VAR_RE = re.compile(r"^(?:[A-Z_][A-Za-z0-9_]*)$")
_ATOM_RE = re.compile(r"^[a-z][A-Za-z0-9_]*$")
_NUMBER_RE = re.compile(r"^-?\d+(?:\.\d+)?$")


def _lower(name: str) -> str:
    """Lower-case the first character — the kit's variable spelling."""
    return name[:1].lower() + name[1:] if name else name


# ---------------------------------------------------------------------------
# Tokeniser / reader
# ---------------------------------------------------------------------------
#
# A hand-written reader rather than a Lark grammar, for one reason: Prolog's
# surface syntax is operator-driven and a grammar that accepted "enough of it"
# would accept operators this module has no reading for. Reading the exact
# fragment by hand makes every refusal explicit and located.

#: A quoted atom, quotes included. The closing backslash of a numeric escape (``\x41\``,
#: ``\101\``) belongs to the escape, so ``'\x41\'`` ends at its last quote; a doubled quote
#: is one quote of the name.
_QUOTED = r"'(?:\\x[0-9A-Fa-f]+\\|\\[0-7]+\\|\\[\s\S]|''|[^'\\])*'"
_QUOTED_RE = re.compile(_QUOTED)

_TOKEN_RE = re.compile(r"""
    (?P<quoted>""" + _QUOTED + r""")   # 'quoted atom'
  | (?P<neg>\\\+)                      # \+   (negation as failure)
  | (?P<neck>:-)                       # :-
  | (?P<arrow>->)                      # ->   (refused; tokenised so the
                                       #       refusal message can name it)
  | (?P<univ>=\.\.)                    # =..
  | (?P<punct>[(),.;\[\]|!])           # structural
  | (?P<name>[A-Za-z_][A-Za-z0-9_]*)   # atom or variable
  | (?P<number>-?\d+(?:\.\d+)?)        # number
  | (?P<other>\S)                      # anything else -> refused, located
""", re.VERBOSE)


_LINE_BREAK_RE = re.compile(r"\r\n?|\n")


def _past_line_comment(text: str, index: int) -> int:
    """The index just past the '%' line comment starting at ``index``: past
    the first line break of ANY convention (LF, CRLF or a bare CR -- text
    handed over as a string, e.g. a learner's hypothesis, may use any), or
    the end of ``text``."""
    match = _LINE_BREAK_RE.search(text, index)
    return len(text) if match is None else match.end()


class _Reader:
    """Position-tracking token cursor over one clause's text."""

    def __init__(self, text: str):
        self.text = text
        self.tokens: List[Tuple[str, str, int]] = []
        index = 0
        while index < len(text):
            if text[index] in " \t\r\n":
                index += 1
                continue
            if text[index] == "%":                      # line comment
                index = _past_line_comment(text, index)
                continue
            match = _TOKEN_RE.match(text, index)
            if match is None:                           # pragma: no cover
                raise PrologParsingError(
                    f"SYNTAX_ERROR: unreadable character at position {index}")
            kind = match.lastgroup
            self.tokens.append((kind, match.group(), match.start()))
            index = match.end()
        self.position = 0

    def peek(self) -> Optional[Tuple[str, str, int]]:
        return (self.tokens[self.position]
                if self.position < len(self.tokens) else None)

    def next(self) -> Tuple[str, str, int]:
        token = self.peek()
        if token is None:
            raise PrologParsingError(
                "SYNTAX_ERROR: the clause ended unexpectedly")
        self.position += 1
        return token

    def expect(self, value: str) -> Tuple[str, str, int]:
        token = self.next()
        if token[1] != value:
            raise PrologParsingError(
                f"SYNTAX_ERROR: expected {value!r} at position {token[2]}, "
                f"found {token[1]!r}")
        return token


#: What an escape in a quoted atom stands for: a character code (hexadecimal or octal), a
#: line continuation, or one character. The last alternative takes any other character.
_ESCAPE_RE = re.compile(
    r"\\(?:x(?P<hex>[0-9A-Fa-f]+)\\?|(?P<octal>[0-7]+)\\?|u(?P<u4>[0-9A-Fa-f]{4})"
    r"|U(?P<u8>[0-9A-Fa-f]{8})|(?P<continuation>\r\n|\r|\n)|(?P<character>[\s\S]))|''")

#: ISO Prolog's symbolic and meta escapes, and the two (``\e``, ``\s``) SWI-Prolog adds.
_CHARACTER_ESCAPES = {
    "a": "\a", "b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t", "v": "\v",
    "e": "\x1b", "s": " ", "\\": "\\", "'": "'", '"': '"', "`": "`",
}


def _unquote(text: str, position: int) -> str:
    """The name a quoted atom spells: its quotes stripped and every escape decoded as
    Prolog decodes it. An escape Prolog does not define is refused: dropping its backslash
    would read ``'a\\qb'`` as the atom ``aqb``, which is another one."""
    def decode(match) -> str:
        if match.group() == "''":
            return "'"
        code = match["hex"] or match["u4"] or match["u8"]
        if code is not None or match["octal"] is not None:
            value = int(code, 16) if code is not None else int(match["octal"], 8)
            if value > 0x10FFFF or 0xD800 <= value <= 0xDFFF:
                raise PrologParsingError(
                    f"SYNTAX_ERROR: the escape {match.group()!r} in the quoted atom at "
                    f"position {position} is no character code")
            return chr(value)
        if match["continuation"] is not None:
            return ""
        character = _CHARACTER_ESCAPES.get(match["character"])
        if character is None:
            raise PrologParsingError(
                f"SYNTAX_ERROR: unknown escape {match.group()!r} in the quoted atom at "
                f"position {position}; write a backslash as '\\\\'")
        return character
    return _ESCAPE_RE.sub(decode, text[1:-1])


class _Parser:
    """One clause, read with an explicit fresh-variable counter for ``_``."""

    def __init__(self, reader: _Reader, negation_as_failure: str, symbols: SourceSymbols):
        self.reader = reader
        self.negation_as_failure = negation_as_failure
        self.symbols = symbols
        self._anonymous = 0
        # What the variables of the clause are called: a name minted for '_' is none of them.
        self._variables = {_lower(value) for kind, value, _ in reader.tokens
                           if kind == "name" and _VAR_RE.match(value)}

    # -- terms ---------------------------------------------------------------

    def term(self) -> Node:
        kind, value, position = self.reader.next()
        if value in _REFUSED:
            raise PrologParsingError(
                f"SYNTAX_ERROR: unsupported construct at position {position}: "
                f"{_REFUSED[value]}")
        if kind == "punct" and value == "[":
            raise PrologParsingError(
                f"SYNTAX_ERROR: list syntax at position {position} — this "
                "importer has no first-order reading for '.'/2 list terms; "
                "rewrite the clause without lists")
        if kind == "number":
            try:
                return Number(_numeral_from_text(value))
            except ValueError as exc:
                raise PrologParsingError(
                    f"SYNTAX_ERROR: at position {position}: {exc}") from None
        if kind == "quoted":
            return self._compound_or_constant(_unquote(value, position))
        if kind != "name":
            raise PrologParsingError(
                f"SYNTAX_ERROR: expected a term at position {position}, found "
                f"{value!r}")
        if value == "_":
            # Each anonymous variable is a DISTINCT fresh one; collapsing them
            # into a single '_' would equate positions Prolog keeps apart, and so
            # would taking the name of a variable the clause writes (_g1 is one).
            while True:
                self._anonymous += 1
                name = f"_g{self._anonymous}"
                if name not in self._variables:
                    return Variable(name)
        if _VAR_RE.match(value):
            return Variable(_lower(value))
        return self._compound_or_constant(value)

    def _compound_or_constant(self, name: str) -> Node:
        token = self.reader.peek()
        if token is not None and token[1] == "(":
            self.reader.next()
            return Function(self.symbols.function(name), self._arguments())
        return Constant(name)

    def _arguments(self) -> List[Node]:
        arguments = [self.term()]
        while True:
            token = self.reader.next()
            if token[1] == ")":
                return arguments
            if token[1] != ",":
                raise PrologParsingError(
                    f"SYNTAX_ERROR: expected ',' or ')' at position "
                    f"{token[2]}, found {token[1]!r}")
            arguments.append(self.term())

    # -- literals and goals --------------------------------------------------

    def _arity(self) -> int:
        """How many arguments the name just read is applied to: counted in the tokens, because
        the arguments of a built-in (``findall(X, (p, q), L)``) need not be terms."""
        depth, count = 0, 1
        for _kind, value, _position in self.reader.tokens[self.reader.position:]:
            if value in ("(", "["):
                depth += 1
            elif value in (")", "]"):
                depth -= 1
            elif value == "," and depth == 1:
                count += 1
            if depth == 0:
                break
        token = self.reader.peek()
        return count if token is not None and token[1] == "(" else 0

    def literal(self, *, head: bool = False) -> Node:
        """One predicate application, as an :class:`Atom`: the head of the clause, or a goal
        of the body (a truth constant for ``true`` and ``fail``)."""
        kind, value, position = self.reader.next()
        if value in _REFUSED:
            raise PrologParsingError(
                f"SYNTAX_ERROR: unsupported construct at position {position}: "
                f"{_REFUSED[value]}")
        if kind == "quoted":
            name = _unquote(value, position)
        elif kind == "name" and not _VAR_RE.match(value):
            name = value
        else:
            raise PrologParsingError(
                f"SYNTAX_ERROR: expected a predicate name at position "
                f"{position}, found {value!r}" +
                (" — a variable cannot be a goal in this fragment"
                 if kind == "name" else ""))
        arity = self._arity()
        if not head and arity == 0 and name in _TRUTH_GOALS:
            return _TRUTH_GOALS[name]
        if is_prolog_builtin(name, arity):
            raise PrologParsingError(
                f"SYNTAX_ERROR: {name}/{arity} at position {position} is a predicate Prolog "
                "itself defines, " +
                ("and no clause can define it again" if head else
                 "and this goal calls it: it is no predicate of the program, and it has no "
                 "reading here") +
                ". Rename the predicate if it is meant to be your own.")
        predicate = self.symbols.predicate(name, arity)
        if arity == 0:
            return Atom(predicate, [])
        self.reader.next()
        return Atom(predicate, self._arguments())

    def _check_negation_allowed(self, spelling: str, position: int) -> None:
        if self.negation_as_failure != "classical":
            raise PrologParsingError(
                f"SYNTAX_ERROR: negation as failure ({spelling}) at position "
                f"{position} — it means 'not derivable', which coincides "
                "with classical ¬ only under the closed world assumption "
                "on a stratified program. Pass "
                "negation_as_failure='classical' to read it as ¬ and "
                "assert that assumption, or rewrite the clause.")

    def _at_not_goal(self, token) -> bool:
        """Whether the goal that starts with ``token`` is ``not(G)``, the other spelling of
        ``\\+ G``."""
        if token[1] not in ("not", "'not'"):
            return False
        self.reader.next()
        arity = self._arity()
        self.reader.position -= 1
        return arity == 1

    def goal(self) -> Node:
        token = self.reader.peek()
        if token is not None and token[0] == "neg":
            self.reader.next()
            self._check_negation_allowed("\\+", token[2])
            return Not(self.goal())
        if token is not None and self._at_not_goal(token):
            self.reader.next()
            self._check_negation_allowed("not/1", token[2])
            self.reader.expect("(")
            inner = self.disjunction()
            self.reader.expect(")")
            return Not(inner)
        if token is not None and token[1] == "(":
            self.reader.next()
            inner = self.disjunction()
            self.reader.expect(")")
            return inner
        return self.literal()

    def conjunction(self) -> Node:
        result = self.goal()
        while True:
            token = self.reader.peek()
            if token is None or token[1] != ",":
                return result
            self.reader.next()
            result = And(result, self.goal())

    def disjunction(self) -> Node:
        result = self.conjunction()
        while True:
            token = self.reader.peek()
            if token is None or token[1] != ";":
                return result
            self.reader.next()
            result = Or(result, self.conjunction())


#: The goals that always succeed and always fail. (As the head of a clause they are
#: built-ins like any other.)
_TRUTH_GOALS = {"true": TRUE, "fail": FALSE, "false": FALSE}


class _Bound(NamedTuple):
    """Which variables have a value when a goal is called: in every case, and in some."""

    surely: FrozenSet[Variable]
    maybe: FrozenSet[Variable]


def _positive_variables(goal: Node) -> FrozenSet[Variable]:
    """The variables that calling ``goal`` can give a value: those outside every negation."""
    if isinstance(goal, (And, Or)):
        return _positive_variables(goal.left) | _positive_variables(goal.right)
    return frozenset() if isinstance(goal, Not) else frozenset(free_variables(goal))


def _quantify_inside_negations(goal: Node, bound: _Bound,
                               later: FrozenSet[Variable]) -> Tuple[Node, _Bound]:
    """``goal`` with the variables local to each negated goal quantified inside the negation.

    ``bound`` says which variables have a value when ``goal`` is called, ``later`` which ones
    a positive goal after it uses. Prolog calls goals from left to right, and ``\\+ G``
    succeeds when NO instance of ``G`` is provable: a variable without a value there is read
    as ``¬∃y G``, and calling ``\\+ G`` gives no variable a value. Returns the goal and what is
    bound after it.
    """
    if isinstance(goal, And):
        left, after = _quantify_inside_negations(
            goal.left, bound, later | _positive_variables(goal.right))
        right, after = _quantify_inside_negations(goal.right, after, later)
        return And(left, right), after
    if isinstance(goal, Or):
        left, after_left = _quantify_inside_negations(goal.left, bound, later)
        right, after_right = _quantify_inside_negations(goal.right, bound, later)
        return Or(left, right), _Bound(after_left.surely & after_right.surely,
                                       after_left.maybe | after_right.maybe)
    if isinstance(goal, Not):
        inner, _ = _quantify_inside_negations(goal.formula, bound, later)
        local = free_variables(inner) - bound.surely
        unclear = local & (bound.maybe | later)
        if unclear:
            names = ", ".join(sorted(v.name for v in unclear))
            raise PrologParsingError(
                f"SYNTAX_ERROR: the negated goal {inner.to_unicode_str()!r} is called before "
                f"its variable(s) {names} surely have a value (a goal that gives it one comes "
                "after the negation, or stands in one branch of a ';' only). Prolog then asks "
                "whether NO instance is provable, whatever the other goal says, and the clause "
                "read as a formula says something else. Put the goal that binds the variable "
                "in front of the negation.")
        return Not(_close(inner, local, "∃")), bound
    variables = frozenset(free_variables(goal))
    return goal, _Bound(bound.surely | variables, bound.maybe | variables)


def _close(formula: Node, variables, quantifier: str) -> Node:
    """Wrap ``formula`` in one quantifier per variable, alphabetically —
    order among quantifiers of the same kind never changes truth, so this is
    purely for deterministic output."""
    result = formula
    for variable in sorted(variables, key=lambda v: v.name, reverse=True):
        result = Quantifier(quantifier, variable, result)
    return result


def parse_prolog_clause(text: str, *, mode: str = "clause",
                        negation_as_failure: str = "refuse") -> Node:
    """Parse ONE Prolog clause (with or without the trailing ``.``).

    Args:
        text: a fact (``p(a).``) or a rule (``h(A) :- b1(A), b2(A).``).
        mode: ``"clause"`` for the standard logical reading (every variable
            universally quantified over the implication) or ``"body"`` for
            just the condition, with body-only variables existentially closed
            and the head's variables left free — see the module docstring for
            why this is the caller's choice and not a default.
        negation_as_failure: ``"refuse"`` (default) or ``"classical"`` to read
            ``\\+`` as ``¬``, asserting the closed world assumption holds (the variables
            that only the negated goal uses are quantified inside: ``¬∃y G``).

    Returns:
        A :class:`~unicode_logic_kit.fol.nodes.Node`. A FACT returns its head
        atom, universally closed over its variables in ``"clause"`` mode and
        returned bare in ``"body"`` mode (a fact has no condition, and
        inventing ``⊤`` would be a formula the caller never wrote).

    Raises:
        ~unicode_logic_kit.fol.prolog_input.PrologParsingError: the text is
            outside the accepted fragment (see
            the module docstring), or ``mode``/``negation_as_failure`` is not
            one of the documented values.
    """
    return _read_clause(text, mode, negation_as_failure,
                        SourceSymbols("Prolog", PrologParsingError))


def _read_clause(text: str, mode: str, negation_as_failure: str,
                 symbols: SourceSymbols) -> Node:
    """:func:`parse_prolog_clause` for a clause of the text whose record is ``symbols``."""
    if mode not in ("clause", "body"):
        raise PrologParsingError(
            f"parse_prolog_clause: unknown mode={mode!r}, expected 'clause' "
            "or 'body'")
    if negation_as_failure not in ("refuse", "classical"):
        raise PrologParsingError(
            "parse_prolog_clause: unknown negation_as_failure="
            f"{negation_as_failure!r}, expected 'refuse' or 'classical'")

    stripped = text.strip()
    if stripped.endswith("."):
        stripped = stripped[:-1]
    if not stripped.strip():
        raise PrologParsingError("SYNTAX_ERROR: empty clause")

    parser = _Parser(_Reader(stripped), negation_as_failure, symbols)
    head = parser.literal(head=True)

    token = parser.reader.peek()
    body: Optional[Node] = None
    if token is not None and token[0] == "neck":
        parser.reader.next()
        body = parser.disjunction()
    leftover = parser.reader.peek()
    if leftover is not None:
        # A refused OPERATOR shows up here rather than inside a goal (it sits
        # between two well-formed goals), so the documented reason has to be
        # consulted at this point too — otherwise `p :- q -> r.` would be
        # reported as a stray token instead of as if-then, and the reader
        # would go looking for a typo.
        if leftover[1] in _REFUSED:
            raise PrologParsingError(
                f"SYNTAX_ERROR: unsupported construct at position "
                f"{leftover[2]}: {_REFUSED[leftover[1]]}")
        raise PrologParsingError(
            f"SYNTAX_ERROR: unexpected {leftover[1]!r} at position "
            f"{leftover[2]} — one clause per call; use parse_prolog_program "
            "for a file")

    if body is None:
        if mode == "body":
            return head
        return _close(head, free_variables(head), "∀")

    if any(isinstance(part, Not) for part in body.walk()):
        given = frozenset(free_variables(head))
        body, _ = _quantify_inside_negations(body, _Bound(given, given), frozenset())

    if mode == "body":
        head_variables = free_variables(head)
        body_only = [v for v in free_variables(body) if v not in head_variables]
        return _close(body, body_only, "∃")
    return _close(Implies(body, head), free_variables(Implies(body, head)), "∀")


def parse_prolog_program(text: str, *, mode: str = "clause",
                         negation_as_failure: str = "refuse") -> List[Node]:
    """Parse every clause in ``text``, in order.

    Clauses are split on a ``.`` that ends a clause — a period followed by
    whitespace or end of input — so a decimal point inside a number and a
    period inside a quoted atom do not split anything.

    Several clauses sharing one head are ALTERNATIVES (Prolog tries them in
    turn), i.e. their bodies are implicitly disjoined. This function returns
    them separately and does NOT combine them: the disjunction only holds
    under the completion of the program, which is an assumption about the
    whole program rather than a fact about these clauses, and asserting it
    silently would strengthen what the caller wrote.

    The clauses are one text: a predicate ``foo`` in one of them and ``'Foo'`` in
    another, which the kit would call by one name, are refused.

    Raises:
        ~unicode_logic_kit.fol.prolog_input.PrologParsingError: as
            :func:`parse_prolog_clause`, with the failing
            clause's text in the message.
    """
    clauses = []
    symbols = SourceSymbols("Prolog", PrologParsingError)
    for chunk in _split_clauses(text):
        try:
            clauses.append(_read_clause(chunk, mode, negation_as_failure, symbols))
        except PrologParsingError as exc:
            raise PrologParsingError(f"{exc} (in clause: {chunk.strip()!r})")
    return clauses


def _split_clauses(text: str) -> List[str]:
    """Clause-terminating periods only: not a decimal point, not inside a
    quoted atom, not inside a line comment."""
    chunks: List[str] = []
    current: List[str] = []
    index = 0
    while index < len(text):
        character = text[index]
        if character == "'":
            quoted = _QUOTED_RE.match(text, index)
            end = quoted.end() if quoted is not None else len(text)      # never closed
            current.append(text[index:end])
            index = end
            continue
        if character == "%":
            index = _past_line_comment(text, index)
            continue
        if character == ".":
            following = text[index + 1] if index + 1 < len(text) else " "
            if following in " \t\r\n":
                chunk = "".join(current).strip()
                if chunk:
                    chunks.append(chunk)
                current = []
                index += 1
                continue
        current.append(character)
        index += 1
    tail = "".join(current).strip()
    if tail:
        chunks.append(tail)
    return chunks


def load_prolog(path: str, *, mode: str = "clause",
                negation_as_failure: str = "refuse") -> List[Node]:
    """Read a ``.pl`` file and parse every clause in it (see
    :func:`parse_prolog_program`)."""
    with open(path, encoding="utf-8") as handle:
        return parse_prolog_program(
            handle.read(), mode=mode, negation_as_failure=negation_as_failure)
