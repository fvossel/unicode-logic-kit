"""Shared machinery for the two third-order HOL exporters.

:mod:`unicode_logic_kit.hol.thirdorder` (classical) and
:mod:`unicode_logic_kit.hol.ho_modal` (the shallow modal embedding) differ in
exactly one thing: whether a proposition is a truth value or a function from
worlds to truth values. Everything BEFORE that decision is the same work —
renaming bound predicate variables apart so a theory-wide signature analysis
answers the right question, collecting the free symbols that need declaring, and
peeling λ-binders off a property argument — so it lives here rather than twice.
"""

import re
from typing import Any, Callable, Dict, Hashable, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from ..fol.nodes import (
    Node, Atom, Quantifier, SecondOrderQuantifier, PredicateTerm,
    Variable, Constant, Function, LambdaVar, Lambda,
)
from ..fol._msfl_nodes import (
    _SORTED_NODE_TYPES, nonempty_sort_axioms, sort_membership_axioms,
)
from ..fol._identifiers import symbol_names
from ..fol._symbol_names import dedupe
from ._names import (
    ISABELLE_RESERVED, NamePool, is_isabelle_identifier, isabelle_lower_word, isabelle_word,
)
from ..fol._truth_constants import truth_value
from ..fol.frames import GeachSpec, resolve_frame
from ..fol.qml import _ACTUALIST_MODES, _thf_name

#: The two kinds of individual symbol a writer declares. A free variable is a PARAMETER of the
#: problem: one unknown element, the same in every formula (see
#: :mod:`unicode_logic_kit.fol._free_parameters`). A constant is a particular element that its
#: name stands for. ``P(x)`` with a free ``x`` and ``P('x')`` are two statements, so the two are
#: two symbols of the output even when they are spelled alike. The string ``"individual"`` is the
#: key the free variable has always had.
FREE_VARIABLE = "individual"
CONSTANT = "constant"

#: The kind of a hybrid nominal, the name of a world.
NOMINAL = "nominal"


def function_kind(arity: int) -> Hashable:
    """The kind of a function symbol of ``arity`` arguments: ``f(a)`` and ``f(a, b)`` hold two
    symbols that are spelled alike, so the arity is part of what a function symbol is. A function
    of no arguments is the constant of its name, as everywhere in the kit."""
    return ("function", arity) if arity else CONSTANT


def is_universal(node: Node) -> bool:
    """Whether the quantifier ``node`` (first or second order) is universal.

    A quantifier spells its type as the glyph (``∀``, ``∃``) or as the word (``forall``,
    ``exists``), and no third spelling means anything.

    Raises:
        ValueError: the type is none of the four, so the node says neither "for all" nor "there
            is", and writing one of the two would be a guess.
    """
    kind = node.type        # type: ignore[attr-defined]
    if kind in ("∀", "forall"):
        return True
    if kind in ("∃", "exists"):
        return False
    raise ValueError(
        f"unknown quantifier type {kind!r}: a quantifier is '∀' / 'forall' or '∃' / 'exists'")


def existing_parameters(names: Iterable[str], mode: str) -> Tuple[str, ...]:
    """The free variables ``names`` that a goal of the modal embeddings has to assume to EXIST.

    A free variable is a parameter: one unknown individual, which exists at the world of
    evaluation (:mod:`unicode_logic_kit.fol.qml`, "A free variable is a parameter"), so
    ``∃x (x = c)`` is valid under every domain regime. Under an actualist ``mode`` a writer
    therefore states the goal ``φ`` as ``existsAt c → φ`` for each of them; under a constant
    domain every individual exists at every world and there is nothing to assume.
    """
    return tuple(names) if mode in _ACTUALIST_MODES else ()


#: The agent-indexed modal families a ``systems=`` option may constrain (``K_a``, ``B_a``,
#: ``Say_a``, ``Want_a``).
AGENT_FAMILIES = ("epistemic", "doxastic", "assertive", "bouletic")


def checked_systems(systems: Optional[Mapping[str, str]], caller: str) -> Dict[str, str]:
    """The ``systems=`` option of a modal writer as a dict (``{}`` for ``None``), checked whole.

    The option SELECTS the logic of a relation, so a family or a system that does not exist is
    refused, whether or not the formula uses it: dropping a mistyped ``"epistemc"`` would write
    the problem of a weaker logic than the one asked for.

    Raises:
        ValueError: a key is not in :data:`AGENT_FAMILIES`, or a value is no system of
            :data:`~unicode_logic_kit.fol.frames.FRAMES` and no spec ``G(m,n,r,s)``.
    """
    checked = dict(systems or {})
    unknown = sorted(str(family) for family in checked if family not in AGENT_FAMILIES)
    if unknown:
        raise ValueError(
            f"{caller}: unknown systems= famil{'y' if len(unknown) == 1 else 'ies'} {unknown} "
            f"(use any of {sorted(AGENT_FAMILIES)}).")
    for family, system in checked.items():
        try:
            resolve_frame(system)
        except ValueError as exc:
            detail = str(exc).replace(f"unknown frame {system!r}",
                                      f"unknown system {system!r} for {family}", 1)
            raise ValueError(f"{caller}: {detail}") from None
    return checked


def checked_frame(frame: str, caller: str) -> Tuple[str, ...]:
    """The conditions of ``frame``, a system name or a Scott–Lemmon spec ``G(m,n,r,s)``.

    Raises:
        ValueError: ``frame`` is neither; the message starts with ``caller``.
    """
    try:
        return resolve_frame(frame)
    except ValueError as exc:
        raise ValueError(f"{caller}: {exc}") from None


def geach_unit(spec: GeachSpec) -> str:
    """The part of a fact name that says which spec it states: ``geach_1_1_1_1``."""
    return "geach_" + "_".join(map(str, spec))


def _geach_parts(spec: GeachSpec, step: Callable[[str, str], str], equal: Callable[[str, str], str],
                 exists: Callable[[List[str], str], str], conj: str,
                 names: Tuple[str, str, str, str, str]) -> Tuple[str, str, str]:
    """The three parts of the condition of ``G(m,n,r,s)``, in the syntax of one target.

    ``∀w u v. w –m→ u ∧ w –r→ v → ∃t. u –n→ t ∧ v –s→ t``, where ``a –k→ b`` is a path of EXACTLY ``k``
    steps, so ``a = b`` for ``k = 0``: the two premises, and what ``t`` has to satisfy. ``names`` are
    the tokens of ``w u v t`` and the stem of the worlds between two steps.
    """
    w, u, v, t, stem = names
    minted = 0

    def path(a: str, b: str, length: int) -> str:
        nonlocal minted
        if length == 0:
            return equal(a, b)
        between = [f"{stem}{minted + k}" for k in range(length - 1)]
        minted += len(between)
        chain = [a, *between, b]
        steps = conj.join(step(x, y) for x, y in zip(chain, chain[1:]))
        return exists(between, steps) if between else steps

    return (path(w, u, spec.m), path(w, v, spec.r),
            path(u, t, spec.n) + conj + path(v, t, spec.s))


def isabelle_geach(spec: GeachSpec, relation: str, world: str, agent: str = "") -> str:
    r"""The condition of ``spec`` on ``relation`` as the text of an Isabelle fact.

    Every variable is bound and carries its type (``world``, and ``agent`` for the first argument
    of an agent-indexed relation): with four zeros the condition is made of equations alone, which fix
    no type.
    """
    index = "a " if agent else ""
    left, right, join = _geach_parts(
        spec, lambda a, b: f"{relation} {index}{a} {b}", lambda a, b: f"{a} = {b}",
        lambda names, body: f"(\\<exists>{' '.join(names)}. {body})", " \\<and> ",
        ("w", "u", "v", "y", "z"))
    binders = ([f"(a::{agent})"] if agent else []) + [f"({x}::{world})" for x in "wuv"]
    return (f"\\<And>{' '.join(binders)}. {left} \\<Longrightarrow> {right} \\<Longrightarrow> "
            f"\\<exists>y. {join}")


def thf_geach(spec: GeachSpec, relation: str, agent: bool = False) -> str:
    """The condition of ``spec`` on ``relation`` as a THF formula over the worlds ``mu``."""
    index = "A @ " if agent else ""
    left, right, join = _geach_parts(
        spec, lambda a, b: f"( {relation} @ {index}{a} @ {b} )", lambda a, b: f"( {a} = {b} )",
        lambda names, body: f"( ? [{', '.join(n + ': mu' for n in names)}] : ( {body} ) )", " & ",
        ("W", "U", "V", "T", "Z"))
    binders = ("A: $i, " if agent else "") + "W: mu, U: mu, V: mu"
    return f"( ! [{binders}] : ( ( {left} & {right} ) => ( ? [T: mu] : ( {join} ) ) ) )"


_LOWER_WORD = re.compile(r"[a-z][A-Za-z0-9_]*\Z")


def functor_stem(name: str) -> str:
    """A TPTP lower word (``[a-z][A-Za-z0-9_]*``) that ``name`` is turned into; NOT injective.

    This is the kit's THF stem (:func:`~unicode_logic_kit.fol.qml._thf_name`: ASCII, a Greek
    letter by its name, any other non-ASCII character as a ``uXXXX`` escape, every other
    character as ``_``, a ``p`` in front of a leading digit, a lower-case initial) with one
    repair: a name that starts with an underscore (``_sk0``, ``-3``) would still not be a lower
    word, so it gets a ``p`` in front as well. Two names can have one stem (``a b`` and ``a_b``);
    :func:`~unicode_logic_kit.fol._symbol_names.dedupe` over one pool is what keeps the symbols
    apart.
    """
    stem = _thf_name(name)
    return stem if _LOWER_WORD.match(stem) else "p" + stem


class UnsupportedHigherOrderNode(NotImplementedError):
    """Raised for an AST node a third-order embedding has no reading for.

    Subclasses NotImplementedError, matching the kit's other export refusals: a
    route that cannot carry a construct says so by name instead of dropping it.
    """


#: The ordering predicates ``<`` ``>`` ``≤`` ``≥``. Neither target format has an
#: ordering on the uninterpreted individual type, so they are ordinary
#: uninterpreted relations (WORLD-relativised in the modal embedding, exactly as
#: :mod:`unicode_logic_kit.fol.qml` reads them) under the stems named here.
ORDERING = {"<": "flt", ">": "fgt", "≤": "fle", "≥": "fge"}

#: The aliases of the CLASSICAL third-order exporter
#: (:mod:`unicode_logic_kit.hol.thirdorder`), which reads ``=`` / ``≠`` as the
#: uninterpreted relations ``feq`` / ``fneq`` — not primitive HOL identity — next to
#: the :data:`ORDERING` predicates. The MODAL exporter
#: (:mod:`unicode_logic_kit.hol.ho_modal`) does NOT use the first two entries: there
#: object identity is RIGID (HOL's own ``=`` over the individual type, no world
#: argument, as in :func:`unicode_logic_kit.fol.qml.qml_is_valid`), so it takes only
#: :data:`ORDERING` and reads ``=`` / ``≠`` through
#: :func:`unicode_logic_kit.hol.isabelle_modal._lower_identity`.
EQUALITY = {"=": "feq", "≠": "fneq", **ORDERING}


def sorted_reading(formulas: Sequence[Node],
                   route: str) -> Tuple[List[Tuple[str, Node]], List[Node]]:
    """A many-sorted problem as the kit reads it: its formulas relativised, and the sort facts.

    There is one universe, and a sort ``S`` is the extension of the unary predicate ``S``
    (see :func:`~unicode_logic_kit.fol._msfl_nodes.sort_membership_axioms`). So ``∀x:S φ`` is
    ``∀x (S(x) → φ)``, ``∃x:S φ`` is ``∃x (S(x) ∧ φ)`` and ``c:S`` is the constant ``c``,
    which is what the relativised formulas say. What they no longer say is that no sort is
    empty and that a sorted constant lies in its sort; those are the facts, to be asserted
    next to the formulas and never inside one of them (a fact conjoined onto a goal would
    become something to prove).

    Returns ``(facts, relativised)``. ``facts`` holds ``(name, formula)`` pairs:
    ``nonempty_sort<i>`` with ``∃x S(x)`` for the i-th sort, then ``sort_member<i>`` with
    ``S(c)`` for the i-th sorted constant, both in the order of first occurrence over all of
    ``formulas``. The names are the ones :mod:`~unicode_logic_kit.hol.isabelle_modal` gives
    the same two families. ``relativised`` are the formulas in their order.

    A predicate quantifier is not sorted: ``∀P`` ranges over the relations on the whole
    universe, with and without sorts. Formulas without a sorted node come back as they
    are, with no facts, so an unsorted problem is written exactly as before.

    Raises:
        NotImplementedError: a bound predicate variable has the name of a sort. The sort and
            the unary predicate of its name are one symbol, so the quantifier would capture
            the guard of ``∀x:S`` and leave the sort unbound.
    """
    formulas = list(formulas)
    sorts = {node.sort for formula in formulas for node in formula.walk()
             if isinstance(node, _SORTED_NODE_TYPES)}
    if not sorts:
        return [], formulas
    bound: Set[str] = set()
    for formula in formulas:
        bound_pred_names(formula, bound)
    clash = sorted(sorts & bound)
    if clash:
        raise NotImplementedError(
            f"{route}: the predicate variable {clash[0]!r} that a second-order quantifier "
            f"binds has the name of a sort of the problem. A sort and the unary predicate "
            f"of its name are ONE symbol, so a quantifier over it would rebind the "
            f"predicate but not the sort; rename the bound predicate variable.")
    facts = [(f"nonempty_sort{i}", axiom)
             for i, axiom in enumerate(nonempty_sort_axioms(*formulas))]
    facts += [(f"sort_member{i}", atom)
              for i, atom in enumerate(sort_membership_axioms(*formulas))]
    return facts, [formula._relativize([]) for formula in formulas]


def peel_lambdas(node: Node) -> Tuple[List[str], Node]:
    """Split a (possibly nested) Lambda into its binder names and its body.

    ``λx. λy. φ`` denotes a binary relation, so the number of binders IS the
    arity of the property the argument denotes.
    """
    names = []
    while isinstance(node, Lambda):
        names.append(node.param.name)
        node = node.body
    return names, node


def rename_bound_pred(node: Node, old: str, new: str) -> Node:
    """Rename every occurrence of the predicate variable ``old`` to ``new``.

    Renames it in HEAD position (``Atom``) and in ARGUMENT position
    (``PredicateTerm``) alike, and stops at an inner binder over the same name,
    whose occurrences belong to that binding rather than this one.
    """
    if isinstance(node, SecondOrderQuantifier) and node.predicate == old:
        return node
    if isinstance(node, Atom) and node.predicate == old:
        return Atom(new, [rename_bound_pred(a, old, new) for a in node.args])
    if isinstance(node, PredicateTerm) and node.name == old:
        return PredicateTerm(new)
    return node.map_children(lambda child: rename_bound_pred(child, old, new))


def rename_apart(formulas: Sequence[Node]) -> Tuple[List[Node], Dict[str, str]]:
    """Give every second-order binder a name unique across ``formulas``.

    A theory-wide signature analysis merges by NAME, and a bound variable's name
    is scoped to its own formula: two axioms may each bind ``P`` at a different
    arity without disagreeing about anything, and a binder may even shadow
    another of the same name inside one formula. Renaming apart first is what
    keeps the analysis answering the question that was actually asked — what the
    FREE symbols are, and what arity each binding really has — instead of a
    false conflict between two local bindings.

    Returns the renamed formulas and a ``{fresh name: original name}`` map. The
    renaming is for the ANALYSIS; emission renders the renamed tree but prints
    the original names back through that map, which is sound because the emitted
    binders reproduce the original scoping exactly.
    """
    # The new names share the formulas with every name of the caller, so each is chosen clear of
    # all of them: a free predicate ``Bound1`` would otherwise be captured by the first binder.
    taken = symbol_names(*formulas)
    counter = 0
    original: Dict[str, str] = {}

    def walk(node: Node) -> Node:
        nonlocal counter
        if isinstance(node, SecondOrderQuantifier):
            counter += 1
            while f"Bound{counter}" in taken:
                counter += 1
            fresh = f"Bound{counter}"
            original[fresh] = node.predicate
            renamed = rename_bound_pred(node.formula, node.predicate, fresh)
            return SecondOrderQuantifier(node.type, fresh, node.arity, walk(renamed))
        return node.map_children(walk)

    return [walk(f) for f in formulas], original


def bound_pred_names(node: Node, acc: Set[str] = None) -> Set[str]:
    """Collect every predicate-variable name bound by a second-order quantifier."""
    acc = set() if acc is None else acc
    if isinstance(node, SecondOrderQuantifier):
        acc.add(node.predicate)
    for child in node._child_nodes():
        bound_pred_names(child, acc)
    return acc


def atom_predicates(node: Node, acc: Set[str] = None) -> Set[str]:
    """Collect every predicate name applied in ``node``."""
    acc = set() if acc is None else acc
    if isinstance(node, Atom) and truth_value(node) is None:
        acc.add(node.predicate)         # (`$true` / `$false` are constants, not predicates)
    for child in node._child_nodes():
        atom_predicates(child, acc)
    return acc


def function_symbols(formulas: Sequence[Node]) -> List[Tuple[str, int]]:
    """The function symbols of ``formulas`` as sorted ``(name, arity)`` pairs: a name that is used
    at two arities is two symbols, with one declaration each (see :func:`function_kind`). One of no
    arguments is a constant and listed by :func:`individual_symbols`."""
    return sorted({(node.name, len(node.args)) for formula in formulas for node in formula.walk()
                   if isinstance(node, Function) and node.args})


def constant_name(node: Constant) -> str:
    """The name of the constant ``node``, which has to be a string.

    Every other kind of name has no identifier in either target, so it is refused here, by
    name, before any text is written.
    """
    if not isinstance(node.name, str):
        raise TypeError(
            f"the name of a constant must be a string, got {node.name!r} "
            f"({type(node.name).__name__}): a constant of that name has no identifier in THF "
            "or in Isabelle; write the name as a string")
    return node.name


def individual_symbols(formulas: Sequence[Node]) -> List[Tuple[str, str]]:
    """The individual symbols of ``formulas`` that a closed theory has to declare, as ``(kind, name)``.

    ``kind`` is :data:`CONSTANT` for a :class:`~unicode_logic_kit.fol.nodes.Constant` (or a
    function of no arguments, which is one) and
    :data:`FREE_VARIABLE` for an object variable bound by no quantifier or λ. A closed HOL theory
    has no free variables, so the second is declared as an individual constant too, but it stays
    the symbol it is: one unknown element, never the constant that is spelled like it.

    The list is sorted by name and, within one name, the free variable comes first; for a formula
    in which no variable is spelled like a constant that is the order of the sorted names.
    """
    variables: Set[str] = set()
    constants: Set[str] = set()

    def walk(node: Node, bound: frozenset) -> None:
        if isinstance(node, Constant):
            constants.add(constant_name(node))
            return
        if isinstance(node, Function) and not node.args:
            constants.add(node.name)            # f() is the constant f, see function_kind
            return
        if isinstance(node, Variable):
            if node.name not in bound:
                variables.add(node.name)
            return
        if isinstance(node, LambdaVar):
            return
        if isinstance(node, Quantifier):
            walk(node.formula, bound | {node.variable.name})
            return
        if isinstance(node, Lambda):
            walk(node.body, bound | {node.param.name})
            return
        for child in node._child_nodes():
            walk(child, bound)

    for formula in formulas:
        walk(formula, frozenset())
    symbols = [(FREE_VARIABLE, name) for name in variables] + [(CONSTANT, name) for name in constants]
    return sorted(symbols, key=lambda symbol: (symbol[1], symbol[0] != FREE_VARIABLE))


class ThfNames:
    """THF identifiers for one problem emitted by a third-order exporter.

    A THF constant and an annotated formula's name must be a lower word: an
    upper-case initial makes a token a VARIABLE, so the kit's ``Positive``/``G``
    written out verbatim is not a constant at all and the problem does not parse.
    Free symbols therefore go through the kit's THF stem (ASCII, lower-case
    initial, see :func:`functor_stem`) and are made unique — keyed by
    ``(kind, name)``, because THF has one namespace for predicates, individuals
    and functions, and pushed off ``reserved`` (the embedding's own functors) so
    ``G`` and ``g``, or a user predicate named ``r``, cannot collide with each
    other or with the accessibility relation. The kinds a writer uses are
    ``"predicate"``, :func:`function_kind` of an arity, ``"nominal"`` and the two of an
    individual, :data:`FREE_VARIABLE` and :data:`CONSTANT`: a free variable and a constant that
    are spelled alike are two symbols with two functors. A bound variable is not
    named here; its token is upper-case (see :func:`bound_token`) and a functor
    lower-case, so a bound variable never has the token of a symbol of this class.
    """

    def __init__(self, reserved: Sequence[str] = ()):
        self._pool = NamePool(reserved)
        self._units: Set[str] = set()

    def functor(self, kind: Hashable, name: str) -> str:
        """The unique THF constant for the free symbol ``name`` of ``kind``."""
        return self._pool.name((kind, name), functor_stem(name))

    def unit(self, name: str) -> str:
        """Claim a unique annotated-formula name derived from ``name``."""
        return dedupe(functor_stem(name), self._units)


#: The names no symbol of the formula takes in an Isabelle theory, the same for every writer
#: (:data:`~unicode_logic_kit.hol._names.ISABELLE_RESERVED`): the constants of HOL that the text of
#: an exporter names itself, and the words of Isabelle's syntax, which are no names at all.
ISABELLE_BUILT_IN = ISABELLE_RESERVED


class IsabelleNames:
    """Isabelle identifiers for the free symbols of one theory emitted by a third-order exporter.

    A symbol is keyed by ``(kind, name)`` (``"predicate"``, :func:`function_kind` of an arity,
    :data:`FREE_VARIABLE`, :data:`CONSTANT`, ``"nominal"``), and the identifiers are made unique
    over ONE pool (:class:`~unicode_logic_kit.hol._names.NamePool`), because an Isabelle
    theory has one namespace for the constants it declares: a constant ``P`` and a predicate
    ``P``, a free variable ``x`` and a constant ``x``, are four symbols and must not be declared
    under one name. ``reserved`` are the names the text already gives a meaning to (the
    embedding's own vocabulary, HOL's ``True`` and ``False``): no symbol takes one of them.

    A name that is an Isabelle identifier (:func:`is_isabelle_identifier`) is written as it is,
    so ``socrates`` and ``Alice`` keep their names and the text of a formula whose symbols are
    plain words is the text it always was. Any other name (``John Doe``, ``G-910``, ``C++``,
    ``2008SummerOlympics``, ``θ``, ``_sk0``, ``P_``) is written under its
    :func:`~unicode_logic_kit.hol._names.isabelle_lower_word`. Names that are identifiers claim
    their own spelling FIRST, so a name that merely sanitises onto one (``a b`` next to ``a_b``)
    is the one pushed to ``a_b_2``.
    """

    def __init__(self, reserved: Iterable[str] = ()):
        self._pool = NamePool(reserved)

    def claim(self, symbols: Iterable[Tuple[Hashable, str]]) -> None:
        """Name ``symbols`` (``(kind, name)`` pairs): those that are identifiers first, each
        group in the order given, so the order a caller gives decides who keeps a contested name."""
        pending = list(symbols)
        for verbatim in (True, False):
            for kind, name in pending:
                if is_isabelle_identifier(name) == verbatim:
                    stem = name if verbatim else isabelle_lower_word(name)
                    # A nominal is a WORLD, which its constant says (``nom_i``), as in the
                    # standard translation and the other modal writers.
                    self._pool.name((kind, name),
                                    f"nom_{isabelle_word(name)}" if kind == NOMINAL else stem)

    def symbol(self, kind: Hashable, name: str) -> str:
        """The identifier of the symbol ``name`` of ``kind`` (named now when it has none yet)."""
        self.claim([(kind, name)])
        return self._pool.name((kind, name), name)


#: What a binder of a formula binds: an individual (an object quantifier, a λ-parameter) or a
#: predicate variable. The two are apart even under one name: in ``∀p p(p)`` the head is a predicate
#: and the argument the bound individual, so a renderer keeps its binders by ``(kind, name)``.
BOUND_INDIVIDUAL = "individual"
BOUND_PREDICATE = "predicate"


def with_arities(formula: Node, arity: Mapping[str, int]) -> Node:
    """``formula`` with every predicate quantifier typed by ``arity`` (its own arity as fallback).

    ``arity`` comes from :func:`~unicode_logic_kit.fol.nodes.analyse_signatures` over the WHOLE
    problem. The arity a quantifier node carries was read off its own formula when that was
    parsed: in ``∃P Pos(P)`` nothing there says that ``Pos`` is about binary predicates, only
    another assumption does.
    """
    node = formula.map_children(lambda child: with_arities(child, arity))
    if isinstance(node, SecondOrderQuantifier):
        return SecondOrderQuantifier(node.type, node.predicate,
                                     arity.get(node.predicate, node.arity), node.formula)
    return node


def name_copied_operands(formula: Node, copied: Callable[[Node], Sequence[str]]
                         ) -> Tuple[Node, List[Tuple[Atom, Node]]]:
    """``formula`` with every operand that would be copied again and again replaced by a letter.

    A writer that spells a connective out at a world can need an operand more than once: ``A → B`` in
    relevant logic is a case split with ``A`` and ``B`` in each case. One such connective costs a
    fixed factor, but one inside the operand of another multiplies it, and the text grows
    exponentially with the nesting. So an operand that is copied AND holds such a connective itself
    is written once, as the definition of a letter, and the letter is what is copied.

    ``copied`` returns the names of the fields of a node whose text its rendering repeats (nothing
    for a connective that repeats none). The result is the rewritten formula and the definitions
    ``(letter, subformula)``, each of which uses the letters before it only. A formula without a
    nested operand of the kind comes back unchanged, without definitions. The letters are nullary
    atoms ``sub1``, ``sub2``, …, spelled like no name of the formula, also after sanitising.
    """
    taken = {functor_stem(name) for name in symbol_names(formula)}
    letters: Dict[Node, Atom] = {}
    counter = 0

    def letter(subformula: Node) -> Atom:
        nonlocal counter
        if subformula not in letters:
            counter += 1
            while f"sub{counter}" in taken:
                counter += 1
            letters[subformula] = Atom(f"sub{counter}", ())
        return letters[subformula]

    def rewrite(node: Node) -> Node:
        operands = [getattr(node, name) for name in copied(node)]

        def child(original: Node) -> Node:
            inner = rewrite(original)
            if any(original is operand for operand in operands) and any(
                    copied(below) for below in inner.walk()):
                return letter(inner)
            return inner

        return node.map_children(child)

    rewritten = rewrite(formula)
    return rewritten, [(name, subformula) for subformula, name in letters.items()]


def bound_token(name: str, suffix: str, scope: Mapping[Any, str]) -> str:
    """An upper-case THF variable token for a binder of ``name``.

    ``scope`` maps each binder further out (:data:`BOUND_INDIVIDUAL` or :data:`BOUND_PREDICATE`,
    and its source name) to its token. The result
    differs from every one of those tokens: ``x`` and ``X`` share a stem, and
    reusing it for an inner binder of a DIFFERENT name would capture the outer
    variable's occurrences inside the body.
    """
    stem = _thf_name(name).upper()
    if not stem[:1].isalpha():
        stem = "V" + stem
    stem += suffix
    taken = set(scope.values())
    token, i = stem, 2
    while token in taken:
        token, i = f"{stem}{i}", i + 1
    return token
