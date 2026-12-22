"""Second-order logic → HOL/THF export (predicate quantification mapped natively).

Classical second-order logic (SOL) extends first-order logic with quantification
over *predicate* variables: ``∀P φ`` / ``∃P φ`` where ``P`` ranges over relations
of a fixed arity on the domain (the toolkit's finite-model partner is
:func:`unicode_logic_kit.semantics.secondorder.satisfies_so`, which brute-forces
every relation ``R ⊆ domain ** arity``). A higher-order logic prover already *has*
predicate quantification, so the embedding here is direct rather than the shallow
world-lifting used for modal logic:

- an object variable ``x`` has THF type ``$i`` (Isabelle: an uninterpreted ``i``);
- a predicate variable ``P`` of arity ``k`` has THF type ``$i > … > $i > $o``
  (``k`` copies of ``$i``), i.e. Isabelle ``i ⇒ … ⇒ i ⇒ bool``;
- a first-order atom ``A(t̄)`` is the application ``( a @ t1 @ … @ tk )``;
- an object quantifier ``∀x`` / ``∃x`` is a THF ``! [X:$i]`` / ``? [X:$i]``;
- a **second-order** quantifier ``∀P/k`` / ``∃P/k`` is a THF
  ``! [P: ($i>…>$i>$o)]`` / ``? [P: …]`` — a quantifier over a predicate-typed
  variable, exactly mirroring the SOL reading.

This is the **monadic-and-up relational** second order: predicate (relation)
variables of any arity, including arity 0 (a Boolean / propositional variable,
type ``$o``). It does NOT cover function-variable quantification or third order
and up — out of scope, matching ``satisfies_so``.

**Free symbols.** In the toolkit's ``second_order`` parser mode a bare lowercase
name parses to a :class:`~unicode_logic_kit.fol.nodes.Variable`. Any object
variable that is *not* bound by an enclosing object quantifier is a **free**
individual; in a closed THF problem / Isabelle theory a free variable is not
admissible, so such free variables are emitted as object **constants** (declared
``$i`` / ``consts … :: i``) — the natural reading of a free individual symbol, and
exactly how the finite-model evaluator would have to interpret it (via the
structure's ``constants``). Bound object variables render as THF uppercase
variables. A predicate is a bound predicate variable inside the scope of a
``SecondOrderQuantifier`` of its name and a free predicate, declared in the
signature, everywhere else: ``P(a) → ∃P P(a)`` holds both.

**Constants and free variables.** A free object variable is a PARAMETER of the problem (one
unknown element, the same in every formula, see :mod:`unicode_logic_kit.fol._free_parameters`)
and a constant is a particular element that its name stands for, so ``P(x)`` with a free ``x``
and ``P('x')`` are two statements. Both are declared as individuals, but as two symbols under
two functors even when they are spelled alike (``x`` and ``x_2``: the variable claims the plain
name). A constant is never looked up among the bound variables, so no binder, of any name,
captures it. A constant of any name has a legal identifier in both targets: a non-ASCII letter
is transliterated, any other character that is no letter, digit or underscore becomes an
underscore, a name that would start with a digit or an underscore gets a ``p`` in front, an
underscore at the end is left out in Isabelle (which refuses such a name), and the
functors are made unique over every kind of symbol, so two names that share a stem (``a b`` and
``a_b``) are still two symbols.

**Standard vs Henkin semantics.** In a real HOL prover the predicate quantifiers
range over the prover's full function space, i.e. **standard (full) second-order
semantics** — the same semantics ``satisfies_so`` realises on a finite domain.
SOL validity under standard semantics is **not semi-decidable** (no complete
proof procedure exists), so an external HOL prover (Leo-III, Satallax,
Sledgehammer) may fail to discharge a valid conjecture even though it is sound.
If you want Henkin (general-models) semantics instead — under which SOL is
effectively first-order and *is* axiomatisable — that is the user's job: add
comprehension axioms and restrict the predicate domain explicitly; this module
does not do it for you. The toolkit only **emits** the THF problem / Isabelle
theory; it does **not** run any prover.

Equality ``=`` / ``≠`` follows the convention of the classical first-order export
(:mod:`~unicode_logic_kit.hol.classical`): an ordinary uninterpreted predicate over ``$i``
(rendered ``feq`` / ``fneq``), **not** primitive HOL identity, unless
``native_equality=True`` asks for the target's own. (The finite-model ``satisfies_so`` reads
``=`` as identity.)

**Numerals.** A numeral is an individual constant identified by its VALUE, written
``n1``, ``n2.5`` (``n2_5`` once sanitised): ``1`` and ``1.0`` are one constant, and
nothing else is known about it. ``+ - * /`` are free function symbols and ``< > ≤ ≥`` free
predicates. A numeral spelled like another symbol of the formula (the constant ``n1`` next
to the number ``1``, or a free object variable ``n1``, which this export declares as an
individual constant) is refused by name, never merged with it. The one numeral that stays
a number is the operand of a comparison with a cardinality, which :func:`to_isabelle_so`
reads over the naturals (see above).

Public API: :func:`to_thf_so`, :func:`to_isabelle_so`.
"""

import math
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, FrozenSet, List, Set, Tuple, Union

from ..fol.nodes import (
    Node, Variable, Constant, Number, Function,
    Atom, Not, And, Or, Xor, Implies, Iff, Quantifier,
    SecondOrderQuantifier, Cardinality, SortedCardinality,
)
from ..fol._msfl_nodes import _SORTED_NODE_TYPES
from ..fol._numeral_symbols import numeral_name, numerals_as_constants, prefixed_numeral_name
from ..fol._symbol_names import dedupe
from ..fol._truth_constants import truth_value
from ._ho_common import FREE_VARIABLE, CONSTANT, constant_name, functor_stem, is_universal
from ._names import ISABELLE_RESERVED, NamePool, isabelle_lower_word
from ._isabelle_binders import (
    PREDICATE, VARIABLE, binder_tokens, collect_binders, declared_names,
)

# `=` / `≠` are uninterpreted structure-relative predicates in this toolkit, NOT
# primitive HOL identity (unless native_equality asks for it). Give them valid distinct
# THF/Isabelle functors.
_PRED_ALIAS = {"=": "feq", "≠": "fneq"}

#: The atoms that ``native_equality=True`` writes as the target's own identity.
_NATIVE_EQUALITY = {("=", 2), ("≠", 2)}

#: The comparisons a cardinality may stand in, in the spelling of HOL.
_COMPARISONS = {"=": "=", "≠": "\\<noteq>", "<": "<", ">": ">", "≤": "\\<le>", "≥": "\\<ge>"}


# ===========================================================================
# Name sanitising (shared spirit with qml._thf_name)
# ===========================================================================

def _functor(name: str) -> str:
    """Turn a free predicate/constant/function name into a THF functor stem (NOT injective).

    The stem is the kit's ASCII lower word (:func:`~unicode_logic_kit.hol._ho_common.functor_stem`):
    a non-ASCII letter is transliterated, any other character that is no letter, digit or
    underscore becomes an underscore, and a name that would start with a digit or an underscore
    gets a ``p`` in front. A name that is already a lower-case word is its own stem.
    """
    if name in _PRED_ALIAS:
        return _PRED_ALIAS[name]
    return functor_stem(name)


def _isa_functor(name: str) -> str:
    """:func:`_functor` for the Isabelle text (NOT injective): the same word without an underscore
    at the end, which Isabelle refuses, and a word for a sign (``+`` is ``plus``)."""
    return isabelle_lower_word(name)


# ===========================================================================
# De-colliding name resolvers (the free symbols of both targets, the THF binders)
# ===========================================================================
#
# Two distinct collision hazards motivate these resolvers:
#
# (1) FREE-SYMBOL COLLAPSE (soundness). A free predicate ``P`` and a free
#     individual ``p`` both pass through :func:`_functor` to the SAME functor
#     ``p`` but need DIFFERENT types (``$i>$o`` vs ``$i``); likewise ``Foo`` and
#     ``foo``. Emitting both yields a duplicate ``p_decl`` with conflicting types
#     and an ill-typed ``( p @ p )``. :class:`_FreeNames` assigns every free
#     symbol a globally UNIQUE functor across the predicate / individual /
#     function categories, and BOTH the declarations and the usages are routed
#     through it so they always agree.
#
# (2) BOUND-VARIABLE CAPTURE (faithfulness). A bound predicate variable renders
#     as ``name.upper()`` and a bound object variable renders as ``name.upper()``
#     too, so case-folding-equal names in nested binders collide: ``∃P ∀p P(p)``
#     would emit ``? [P:($i>$o)] : ! [P:$i] : ( P @ P )`` — the object binder
#     shadows the predicate binder and ``P @ P`` is ill-typed. :class:`_Scope`
#     gives bound predicate-variables and bound object-variables ONE shared,
#     never-reused pool of uppercase tokens, so distinct bound ``(kind, name)``
#     pairs always get distinct tokens.


class _FreeNames:
    """Resolve every FREE symbol to a globally-unique functor of the target.

    Built once from :func:`_signature` so that declarations (:func:`_thf_signature`)
    and usages (:func:`_thf`, :func:`_thf_term`) draw the SAME functor for the
    same symbol. Predicates, individuals (constants / numbers / free object
    variables) and functions live in lookup tables of their own but share ONE pool of
    emitted functors (:class:`~unicode_logic_kit.hol._names.NamePool`), so a free predicate
    ``P`` and a free individual ``p`` — both with the word ``p`` — get distinct functors
    (``p`` and ``p_2``). A predicate and a function are keyed by ``(name, arity)``: one
    name at two arities is two symbols. Iteration is sorted within each category and
    categories are claimed predicate → individual → function, so the result is deterministic.

    A constant (``ind``) and a free object variable (``var``) are two symbols even when
    they are spelled alike: the variable is a parameter of the problem, one unknown element,
    and the constant a particular one, so ``P(x)`` with a free ``x`` and ``P('x')`` are two
    statements. Both are declared as individuals of type ``$i``, under two functors; the free
    variable claims the shared name first (``x``), the constant gets the next one (``x_2``).

    ``stem`` is the word of a name in the target (:func:`_functor` for THF, :func:`_isa_functor`
    for Isabelle) and ``reserved`` the spellings no symbol takes there.
    """

    def __init__(self, formula: Node, stem: Callable[[str], str], reserved=frozenset(),
                 native_equality: bool = False):
        self.native_equality = native_equality
        self.signature = _signature(formula, native_equality)
        pool = NamePool(reserved)
        # The names the Isabelle text gives its binders, ``{(kind, name): token}``: filled by
        # :func:`to_isabelle_so` once the declarations are known (THF names its binders itself).
        self.binder: Dict[Tuple[str, str], str] = {}
        #: The binder of a map between two sets (see :func:`_isa_sizes`), named with the others.
        self.map = "f"
        self.pred = {(name, arity): pool.name(("predicate", name, arity), stem(name))
                     for name, arity in sorted(self.signature.preds)}
        self.var: Dict[str, str] = {}
        self.ind: Dict[str, str] = {}
        for kind, name in self.signature.individuals():
            (self.var if kind == FREE_VARIABLE else self.ind)[name] = pool.name(
                (kind, name), stem(name))
        self.func = {(name, arity): pool.name(("function", name, arity), stem(name))
                     for name, arity in sorted(self.signature.funcs)}


class _Scope:
    """A shared, never-reused token pool for bound predicate AND object variables.

    A binder calls :meth:`bind`, which returns a *new* :class:`_Scope` whose
    mapping is the parent's extended with a fresh uppercase token for this
    ``(kind, name)`` — fresh against EVERY token in scope, regardless of kind, so
    a predicate binder ``P`` and an inner object binder ``p`` never both render as
    ``P``. The token is looked up by ``(kind, name)`` so a bound variable resolves
    to the same token at its binder and at every applied occurrence.
    """

    __slots__ = ("_tokens", "_used")

    def __init__(self, tokens=None, used=None):
        self._tokens: Dict = dict(tokens or {})
        self._used = set(used or ())

    def bind(self, kind: str, name: str) -> "_Scope":
        used = set(self._used)
        base = _functor(name).upper() or "V"
        # An all-non-alnum name could upper-case to something starting with a
        # digit / underscore; guarantee a legal THF variable head.
        if not base[:1].isalpha():
            base = "V" + base
        token = dedupe(base, used)
        tokens = dict(self._tokens)
        tokens[(kind, name)] = token
        return _Scope(tokens, used)

    def token(self, kind: str, name: str) -> str:
        return self._tokens[(kind, name)]


# ===========================================================================
# Scope analysis: bound predicate vars, bound object vars, free symbols
# ===========================================================================

@dataclass
class _Signature:
    """The free symbols of a formula: ``(name, arity)`` of the predicates and functions, the names
    of the constants and of the free object variables."""

    preds: Set[Tuple[str, int]] = field(default_factory=set)
    funcs: Set[Tuple[str, int]] = field(default_factory=set)
    consts: Set[str] = field(default_factory=set)
    free_vars: Set[str] = field(default_factory=set)

    def individuals(self) -> List[Tuple[str, str]]:
        """The individual symbols as ``(kind, name)``, sorted by name, a free variable before a
        constant of its spelling (for a formula without such a pair: the sorted names)."""
        symbols = ([(FREE_VARIABLE, name) for name in self.free_vars]
                   + [(CONSTANT, name) for name in self.consts])
        return sorted(symbols, key=lambda symbol: (symbol[1], symbol[0] != FREE_VARIABLE))


def _signature(formula: Node, native_equality: bool = False) -> _Signature:
    """Collect the free predicates, constants, functions and object variables of ``formula``.

    Whether an occurrence is free is decided by the binders AROUND it, not by whether its name is
    bound somewhere: in ``P(a) → ∃P P(a)`` the first ``P`` is a symbol of the problem and the
    second a predicate variable. A numeral is the constant of its value (see
    :func:`_numerals_as_constants`). A comparison of a cardinality is arithmetic and names no
    predicate, and neither does ``=`` / ``≠`` when it is the target's identity
    (``native_equality``).

    Raises:
        NotImplementedError: a predicate variable is applied to another number of arguments than
            its quantifier binds it at; no type of the target fits both.
    """
    found = _Signature()

    def walk(node: Node, preds: Dict[str, int], variables: FrozenSet[str]) -> None:
        if isinstance(node, Variable):
            if node.name not in variables:
                found.free_vars.add(node.name)
            return
        if isinstance(node, Quantifier):
            walk(node.formula, preds, variables | {node.variable.name})
            return
        if isinstance(node, SecondOrderQuantifier):
            walk(node.formula, {**preds, node.predicate: node.arity}, variables)
            return
        if isinstance(node, (Cardinality, SortedCardinality)):
            if isinstance(node, SortedCardinality):
                # The sort guard becomes a free unary predicate over the matrix.
                found.preds.add((node.sort, 1))
            walk(node.formula, preds, variables | {node.variable.name})
            return
        if isinstance(node, Constant):
            found.consts.add(constant_name(node))
        elif isinstance(node, Function) and node.args:
            found.funcs.add((node.name, len(node.args)))
        elif isinstance(node, Function):
            found.consts.add(node.name)     # a function of no arguments is the constant of its name
        elif isinstance(node, Atom):
            symbol = (node.predicate, len(node.args))
            if node.predicate in preds:
                if preds[node.predicate] != len(node.args):
                    raise NotImplementedError(
                        f"hol.secondorder: the predicate variable {node.predicate!r} is bound with "
                        f"arity {preds[node.predicate]} and applied to {len(node.args)} argument(s), "
                        "so no predicate type fits its quantifier.")
            elif (truth_value(node) is None and not _compares_sizes(node)
                    and not (native_equality and symbol in _NATIVE_EQUALITY)):
                found.preds.add(symbol)
        for child in node._child_nodes():
            walk(child, preds, variables)

    walk(formula, {}, frozenset())
    return found


def _compares_sizes(node: Atom) -> bool:
    """Whether ``node`` compares the size of a set with a number or with another size."""
    return node.predicate in _COMPARISONS and len(node.args) == 2 and any(
        isinstance(arg, (Cardinality, SortedCardinality)) for arg in node.args)


def _numerals_as_constants(formula: Node, where: str) -> Node:
    """``formula`` with every numeral written as the constant ``n1``, ``n2.5``, ... of its VALUE.

    A numeral is a constant identified by its value (``1`` and ``1.0`` are one constant), and
    ``+ - * /`` and ``< > ≤ ≥`` are ordinary function and predicate symbols here. The one
    numeral left as a ``Number`` is the operand of a comparison with a cardinality
    (``|{x : P(x)}| ≥ 2``): that comparison is arithmetic over the naturals (HOL's ``card``),
    and the operand is the number it compares the count with, not an individual.

    Raises:
        NotImplementedError: a constant, a function or a free object variable (which this
            export reads as an individual constant) is spelled like the constant of a
            numeral of the formula (``n1`` next to the number ``1``): they would be ONE
            symbol, and a numeral is not the constant of the same spelling.
    """
    [rewritten], names = numerals_as_constants([formula], where=where, spell=prefixed_numeral_name,
                                               counting_comparisons=True)
    clash = sorted(names & _signature(rewritten).free_vars)
    if clash:
        raise NotImplementedError(
            f"{where}: the free object variable {clash[0]!r} is exported as an individual "
            "constant of that name, and so is the numeral whose constant is spelled alike, so "
            "the two would read as one name. A numeral is a constant of its own, identified by "
            f"its value, and the kit does not put it next to a variable of its spelling; "
            f"rename the variable {clash[0]!r}.")
    return rewritten


# ===========================================================================
# (A) TPTP THF export
# ===========================================================================

def _sorted_hint(node: Node, writer: str) -> str:
    """What to say after the refusal of a many-sorted node: which writer takes the formula.

    The writers of this module state one formula and no axioms, and a many-sorted formula
    needs its sorts stated next to it (no sort is empty, a sorted constant lies in its
    sort). :mod:`unicode_logic_kit.hol.thirdorder` writes those axioms, and second-order
    syntax is part of what it reads. Empty for a node that is not a sorted one.
    """
    if not isinstance(node, _SORTED_NODE_TYPES):
        return ""
    return (f" A many-sorted formula is written by hol.thirdorder.{writer}, which states "
            f"the sorts as axioms next to it.")


def _thf_pred_type(arity: int) -> str:
    """THF type of an arity-``k`` predicate variable: ``$i > … > $i > $o``.

    Arity 0 is the Boolean case, type ``$o``.
    """
    return " > ".join(["$i"] * arity + ["$o"]) if arity else "$o"


def _thf_term(node: Node, scope: "_Scope", free: "_FreeNames") -> str:
    """Render an individual term in THF.

    A ``Variable`` bound by an enclosing object quantifier renders as its scope
    token (an uppercase THF variable, de-collided against every bound symbol);
    otherwise it is a free individual functor drawn from ``free``. Constants /
    numbers / functions resolve through ``free`` so a usage always matches its
    declaration. A constant is never looked up among the bound variables.
    """
    if isinstance(node, Variable):
        try:
            return scope.token("obj", node.name)
        except KeyError:
            return free.var[node.name]            # free individual functor
    if isinstance(node, Constant):
        return free.ind[node.name]
    if isinstance(node, Number):
        raise NotImplementedError(
            f"to_thf_so: the number {numeral_name(node.value)} is compared with a cardinality, "
            "and TH0 has no built-in finite-set theory to state that — use to_isabelle_so, "
            "which embeds |{v : φ}| as HOL's ``card {v. φ}`` over the naturals.")
    if isinstance(node, Function):
        if not node.args:
            return free.ind[node.name]
        head = free.func[(node.name, len(node.args))]
        return "( " + " @ ".join([head] + [_thf_term(a, scope, free) for a in node.args]) + " )"
    if isinstance(node, (Cardinality, SortedCardinality)):
        raise NotImplementedError(
            "to_thf_so: TH0 has no built-in finite-set theory, so a faithful "
            "cardinality encoding is not available here — use to_isabelle_so, "
            "which embeds |{v : φ}| as HOL's ``card {v. φ}``.")
    raise NotImplementedError(
        f"to_thf_so: unsupported term {type(node).__name__}.")


def _thf(node: Node, scope: "_Scope", free: "_FreeNames") -> str:
    """Render a second-order formula as a THF term of type ``$o``.

    ``scope`` resolves currently-bound predicate-variable and object-variable
    names to their (mutually de-collided) uppercase THF tokens; ``free`` resolves
    free symbols to their unique functors.
    """
    if isinstance(node, Atom):
        if truth_value(node) is not None:
            return "$true" if truth_value(node) else "$false"
        args = [_thf_term(a, scope, free) for a in node.args]    # refuses a cardinality by name
        if free.native_equality and (node.predicate, len(args)) in _NATIVE_EQUALITY:
            return f"( {args[0]} {'=' if node.predicate == '=' else '!='} {args[1]} )"
        try:
            head = scope.token("pred", node.predicate)   # bound predicate VARIABLE
        except KeyError:
            head = free.pred[(node.predicate, len(args))]        # free predicate functor
        if not args:
            return head
        return "( " + " @ ".join([head] + args) + " )"
    if isinstance(node, Not):
        return f"( ~ {_thf(node.formula, scope, free)} )"
    if isinstance(node, And):
        return f"( {_thf(node.left, scope, free)} & {_thf(node.right, scope, free)} )"
    if isinstance(node, Or):
        return f"( {_thf(node.left, scope, free)} | {_thf(node.right, scope, free)} )"
    if isinstance(node, Xor):
        return f"( {_thf(node.left, scope, free)} <~> {_thf(node.right, scope, free)} )"
    if isinstance(node, Implies):
        return f"( {_thf(node.left, scope, free)} => {_thf(node.right, scope, free)} )"
    if isinstance(node, Iff):
        return f"( {_thf(node.left, scope, free)} <=> {_thf(node.right, scope, free)} )"
    if isinstance(node, Quantifier):
        x = node.variable.name
        q = "!" if is_universal(node) else "?"
        inner_scope = scope.bind("obj", x)
        inner = _thf(node.formula, inner_scope, free)
        return f"( {q} [{inner_scope.token('obj', x)}: $i] : {inner} )"
    if isinstance(node, SecondOrderQuantifier):
        # Predicate quantifier mapped DIRECTLY to a THF quantifier over a
        # predicate-typed variable of the inferred arity.
        p = node.predicate
        q = "!" if is_universal(node) else "?"
        typ = _thf_pred_type(node.arity)
        inner_scope = scope.bind("pred", p)
        inner = _thf(node.formula, inner_scope, free)
        return f"( {q} [{inner_scope.token('pred', p)}: ( {typ} )] : {inner} )"
    raise NotImplementedError(
        f"to_thf_so: {type(node).__name__} is outside the second-order fragment "
        "supported by the THF export." + _sorted_hint(node, "to_thf_to"))


def _thf_signature(free: "_FreeNames") -> List[str]:
    """Type declarations for free predicates / constants / functions.

    Each free symbol is declared under the UNIQUE functor ``free`` assigned it, so
    a free predicate and a free individual that would otherwise both lower-case to
    the same name get distinct, single-typed declarations (no duplicate ``_decl``,
    no conflicting types). Second-order-bound predicate variables are omitted:
    they are THF bound variables introduced by their binders, not problem-level
    symbols.
    """
    decls = []
    for (name, arity), f in free.pred.items():
        typ = _thf_pred_type(arity)
        decls.append(f"thf({f}_decl, type, ( {f} : ( {typ} ) )).")
    for kind, name in free.signature.individuals():
        f = (free.var if kind == FREE_VARIABLE else free.ind)[name]
        decls.append(f"thf({f}_decl, type, ( {f} : $i )).")
    for (name, arity), f in free.func.items():
        typ = " > ".join(["$i"] * (arity + 1))
        decls.append(f"thf({f}_decl, type, ( {f} : ( {typ} ) )).")
    return decls


def to_thf_so(formula: Node, conjecture: bool = True, native_equality: bool = False) -> str:
    """Emit a complete TPTP **THF** problem for a second-order formula.

    Object individuals inhabit ``$i``; a predicate variable ``P`` of arity ``k``
    is quantified at THF type ``$i > … > $i > $o``, so each ``∀P`` / ``∃P`` maps
    one-to-one to a higher-order quantifier — the natural SOL → HOL reading. The
    output declares every free predicate / constant / function symbol (free object
    variables are emitted as ``$i`` constants) and ends with the formula as a
    ``conjecture`` (``conjecture=True``) or an ``axiom`` (``conjecture=False``),
    ready for a higher-order ATP (Leo-III, Satallax).

    Semantics is **standard / full** second order in such a prover (predicate
    quantifiers range over the full function space), matching ``satisfies_so``.
    SOL validity under standard semantics is **not semi-decidable**, so a sound
    prover may still fail to close a valid conjecture; the toolkit only emits the
    problem, it does not run any prover. For Henkin (general-models) semantics,
    add your own comprehension axioms.

    Equality ``=`` / ``≠`` is emitted as an ordinary uninterpreted relation over
    ``$i`` (``feq`` / ``fneq``), not primitive HOL identity. With ``native_equality=True`` it is
    THF's own infix ``=`` / ``!=``, the identity :func:`satisfies_so` reads; a formula that a
    translation built on identity (such as the functionality of a Skolem relation) needs it.
    """
    formula = _numerals_as_constants(formula, "to_thf_so")
    role = "conjecture" if conjecture else "axiom"
    lines = [
        "% Direct second-order -> HOL embedding (predicate quantifiers are native).",
        "% Standard (full) second-order semantics in a HOL prover; SOL validity is",
        "% NOT semi-decidable, so a sound prover may fail to close a valid goal.",
    ]
    free = _FreeNames(formula, _functor, native_equality=native_equality)
    lines += _thf_signature(free)
    lines.append(f"thf(goal, {role}, ( {_thf(formula, _Scope(), free)} )).")
    return "\n".join(lines) + "\n"


# ===========================================================================
# (B) Isabelle/HOL export
# ===========================================================================

# Isabelle symbol macros (ASCII \<...> forms render as the Unicode glyphs).
_ISA = {
    "not": "\\<not>",
    "and": "\\<and>",
    "or": "\\<or>",
    "imp": "\\<longrightarrow>",
    "iff": "\\<longleftrightarrow>",
    "forall": "\\<forall>",
    "exists": "\\<exists>",
    "Rightarrow": "\\<Rightarrow>",
}
_ARROW = _ISA["Rightarrow"]


def _isa_pred_type(arity: int) -> str:
    """Isabelle type of an arity-``k`` predicate variable: ``i ⇒ … ⇒ i ⇒ bool``."""
    return (" " + _ARROW + " ").join(["i"] * arity + ["bool"]) if arity else "bool"


def _isa_fun_type(arity: int) -> str:
    """Isabelle type of an arity-``k`` function: ``i ⇒ … ⇒ i`` (k+1 copies of i)."""
    return (" " + _ARROW + " ").join(["i"] * (arity + 1))


def _isa_term(node: Node, bvars: FrozenSet[str], free: "_FreeNames") -> str:
    """Render an individual term in Isabelle (curried application, no commas).

    A bound object variable keeps its name unless a symbol of the theory is spelled like it
    (``free.binder``, see :mod:`unicode_logic_kit.hol._isabelle_binders`); a free object
    variable is a declared individual constant whose functor is drawn from ``free`` — the SAME
    de-colliding resolver the declarations use, so a free individual never collides
    with a free predicate (which would emit two ``consts`` of the same name).
    """
    if isinstance(node, Variable):
        return free.binder.get((VARIABLE, node.name), node.name) if node.name in bvars else free.var[node.name]
    if isinstance(node, Constant):
        return free.ind[node.name]
    if isinstance(node, Number):
        raise NotImplementedError(
            f"to_isabelle_so: the number {numeral_name(node.value)} is an operand of a comparison "
            "with a cardinality (a natural number), not an individual: it cannot be the argument "
            "of a predicate or a function.")
    if isinstance(node, Function):
        if not node.args:
            return free.ind[node.name]
        head = free.func[(node.name, len(node.args))]
        return "(" + " ".join([head] + [_isa_term(a, bvars, free) for a in node.args]) + ")"
    if isinstance(node, (Cardinality, SortedCardinality)):
        raise NotImplementedError(
            "to_isabelle_so: a cardinality term is supported only as an operand "
            "of a comparison (= ≠ < > ≤ ≥), where it embeds as HOL's "
            "``card {v. φ}``; as an argument of an uninterpreted predicate or "
            "function it would need type nat where individuals are expected.")
    raise NotImplementedError(
        f"to_isabelle_so: unsupported term {type(node).__name__}.")


def _isa_set(node: Any, bpreds: FrozenSet[str], bvars: FrozenSet[str],
             free: "_FreeNames") -> str:
    """The set ``{v::i. φ}`` that the cardinality term ``node`` counts.

    The sorted variant guards the matrix with its sort predicate. The binder carries its type: a
    matrix that does not use ``v`` leaves it open, and the set would be one of another type.
    """
    v = free.binder.get((VARIABLE, node.variable.name), node.variable.name)
    matrix = _isa(node.formula, bpreds, bvars | {node.variable.name}, free)
    if isinstance(node, SortedCardinality):
        matrix = f"(({free.pred[(node.sort, 1)]} {v}) \\<and> {matrix})"
    return f"{{{v}::i. {matrix}}}"


#: ``a OP b`` read from right to left: ``3 ≤ |S|`` is ``|S| ≥ 3``.
_MIRRORED = {"=": "=", "≠": "≠", "<": ">", ">": "<", "≤": "≥", "≥": "≤"}


def _isa_size(counted: str, op: str, number: Union[int, float]) -> str:
    """``|counted| OP number`` for a set of individuals and a real number.

    HOL's ``card`` is a total function into ``nat`` whose value at an INFINITE set is 0, and the
    type ``i`` may be infinite. A size is therefore ``card`` where the set is finite, and an
    infinite set has more elements than any number: it satisfies ``>``, ``≥`` and ``≠`` and
    fails ``<``, ``≤`` and ``=``. (``card S = 3`` says by itself that ``S`` is finite.)

    A size is a natural number, so a bound that is none is replaced by the natural one that says
    the same (``> 2.5`` is ``> 2``), and a comparison no size (every size) satisfies is ``False``
    (``True``): ``nat`` has no literal for 2.5 or -1.
    """
    numeral_name(number)            # refuses inf and nan by name
    if op == "≠":
        return f"(\\<not> {_isa_size(counted, '=', number)})"
    if op == "=" and number != math.floor(number):
        return "False"
    # <, ≥ step at the next natural number, ≤, > at the previous one; a natural number is both.
    bound = math.ceil(number) if op in ("<", "≥") else math.floor(number)
    if bound < 0 or (bound == 0 and (op == "<" or (op == "≥" and number < 0))):
        return "True" if op in (">", "≥") else "False"
    size = f"((card {counted}) {_COMPARISONS[op]} {bound})"
    if op in (">", "≥"):
        return f"((\\<not> (finite {counted})) \\<or> {size})"
    return size if op == "=" and bound > 0 else f"((finite {counted}) \\<and> {size})"


def _isa_sizes(left: str, op: str, right: str, map_name: str) -> str:
    """``|left| OP |right|`` for two sets of individuals, finite or not.

    Two sets have the same size when a bijection leads from one to the other, and ``|A| ≤ |B|``
    when an injection leads from ``A`` into ``B``; on finite sets that is the comparison of their
    ``card`` values. Two sizes are always comparable, so ``|A| < |B|`` is ``¬ |B| ≤ |A|``.
    ``map_name`` is the bound map, spelled like nothing else in the text.
    """
    if op == "≠":
        return f"(\\<not> {_isa_sizes(left, '=', right, map_name)})"
    if op in (">", "≥"):
        return _isa_sizes(right, _MIRRORED[op], left, map_name)
    if op == "<":
        return f"(\\<not> {_isa_sizes(right, '≤', left, map_name)})"
    binder = f"\\<exists>{map_name}::{_isa_fun_type(1)}."
    if op == "=":
        return f"({binder} (bij_betw {map_name} {left} {right}))"
    return (f"({binder} ((inj_on {map_name} {left}) \\<and> "
            f"(({map_name} ` {left}) \\<subseteq> {right})))")


def _isa_comparison(node: Atom, bpreds: FrozenSet[str], bvars: FrozenSet[str],
                    free: "_FreeNames") -> str:
    """A comparison of a cardinality with a number or with another cardinality.

    The comparison is numeric, so an individual-typed operand is a category error (the same
    rule the Tarskian evaluator enforces).
    """
    left, right = node.args
    for operand in node.args:
        if not isinstance(operand, (Cardinality, SortedCardinality, Number)):
            raise NotImplementedError(
                "to_isabelle_so: a comparison with a cardinality operand is NUMERIC — "
                "the other operand must be a Number or another cardinality term, not an "
                f"individual ({type(operand).__name__}).")
    if isinstance(left, Number):
        return _isa_size(_isa_set(right, bpreds, bvars, free), _MIRRORED[node.predicate], left.value)
    if isinstance(right, Number):
        return _isa_size(_isa_set(left, bpreds, bvars, free), node.predicate, right.value)
    return _isa_sizes(_isa_set(left, bpreds, bvars, free), node.predicate,
                      _isa_set(right, bpreds, bvars, free), free.map)


def _isa(node: Node, bpreds: FrozenSet[str], bvars: FrozenSet[str], free: "_FreeNames") -> str:
    """Render a second-order formula as an Isabelle/HOL boolean term."""
    if isinstance(node, Atom):
        if truth_value(node) is not None:
            return "True" if truth_value(node) else "False"
        if _compares_sizes(node):
            # Numeric reading: the size of a set is a number, so the comparison is arithmetic,
            # not an uninterpreted relation over individuals — mirroring semantics.tarski.
            return _isa_comparison(node, bpreds, bvars, free)
        args = [_isa_term(a, bvars, free) for a in node.args]
        if free.native_equality and (node.predicate, len(args)) in _NATIVE_EQUALITY:
            return f"({args[0]} {_COMPARISONS[node.predicate]} {args[1]})"
        head = (free.binder.get((PREDICATE, node.predicate), node.predicate) if node.predicate in bpreds
                else free.pred[(node.predicate, len(args))])
        if not args:
            return head
        return "(" + " ".join([head] + args) + ")"
    if isinstance(node, Not):
        return f"({_ISA['not']} {_isa(node.formula, bpreds, bvars, free)})"
    if isinstance(node, And):
        return f"({_isa(node.left, bpreds, bvars, free)} {_ISA['and']} {_isa(node.right, bpreds, bvars, free)})"
    if isinstance(node, Or):
        return f"({_isa(node.left, bpreds, bvars, free)} {_ISA['or']} {_isa(node.right, bpreds, bvars, free)})"
    if isinstance(node, Xor):
        # x XOR y  ≡  ¬(x ↔ y)
        return f"({_ISA['not']} ({_isa(node.left, bpreds, bvars, free)} {_ISA['iff']} {_isa(node.right, bpreds, bvars, free)}))"
    if isinstance(node, Implies):
        return f"({_isa(node.left, bpreds, bvars, free)} {_ISA['imp']} {_isa(node.right, bpreds, bvars, free)})"
    if isinstance(node, Iff):
        return f"({_isa(node.left, bpreds, bvars, free)} {_ISA['iff']} {_isa(node.right, bpreds, bvars, free)})"
    if isinstance(node, Quantifier):
        x = node.variable.name
        q = _ISA["forall"] if is_universal(node) else _ISA["exists"]
        inner = _isa(node.formula, bpreds, bvars | {x}, free)
        return f"({q}{free.binder.get((VARIABLE, x), x)}::i. {inner})"
    if isinstance(node, SecondOrderQuantifier):
        p = node.predicate
        q = _ISA["forall"] if is_universal(node) else _ISA["exists"]
        typ = _isa_pred_type(node.arity)
        inner = _isa(node.formula, bpreds | {p}, bvars, free)
        return f"({q}{free.binder.get((PREDICATE, p), p)}::{typ}. {inner})"
    raise NotImplementedError(
        f"to_isabelle_so: {type(node).__name__} is outside the second-order "
        "fragment supported by the Isabelle export." + _sorted_hint(node, "to_isabelle_to"))


def _isa_signature(free: "_FreeNames") -> List[str]:
    """``consts`` declarations for free predicates / constants / functions.

    Each symbol is declared under the unique functor ``free`` assigned it, so a free
    predicate and a free individual that both lower-case to the same name get two
    DISTINCT ``consts`` (Isabelle rejects duplicate constant declarations).
    """
    decls = []
    for kind, name in free.signature.individuals():
        decls.append(f"consts {(free.var if kind == FREE_VARIABLE else free.ind)[name]} :: \"i\"")
    for (name, arity), f in free.func.items():
        decls.append(f"consts {f} :: \"{_isa_fun_type(arity)}\"")
    for (name, arity), f in free.pred.items():
        decls.append(f"consts {f} :: \"{_isa_pred_type(arity)}\"")
    return decls


def to_isabelle_so(formula: Node, name: str = "SO_Goal", native_equality: bool = False) -> str:
    """Emit a self-contained Isabelle/HOL theory for a second-order formula.

    Individuals inhabit an uninterpreted type ``i``; a predicate variable ``P`` of
    arity ``k`` is bound at type ``i ⇒ … ⇒ i ⇒ bool``, so each ``∀P`` / ``∃P``
    becomes a native HOL ``∀`` / ``∃`` over a predicate type — the direct SOL → HOL
    reading. Free predicate / constant / function symbols (and free object
    variables, as individual constants) are introduced with ``consts``; the
    formula is stated as a ``lemma`` left ``oops`` (replace with ``by auto`` /
    ``by blast`` / ``sledgehammer``).

    As with :func:`to_thf_so`, this is **standard (full)** second-order semantics
    in Isabelle/HOL; SOL validity is not semi-decidable, so Sledgehammer may fail
    on a valid lemma. The toolkit emits the theory only — it does not run
    Isabelle. Equality ``=`` / ``≠`` is an uninterpreted relation (``feq`` /
    ``fneq``), not HOL ``=``; with ``native_equality=True`` it is HOL's own identity.

    ``|{v : φ}|`` is the number of individuals that satisfy ``φ``, and the type ``i`` may be
    infinite. HOL's ``card`` gives an infinite set the value 0, so a comparison with a number
    says on which side an infinite set stands (``(finite S) ∧ card S ≤ 3``, ``¬ finite S ∨ card S
    ≥ 3``), and two sizes are compared through a map between the two sets (:func:`_isa_sizes`). A
    bound that is no natural number is replaced by the natural one that says the same (``> 2.5`` is
    ``> 2``).

    ``name`` becomes the theory name; it must be a legal Isabelle identifier (it is
    also conventionally the ``.thy`` file's base name).
    """
    formula = _numerals_as_constants(formula, "to_isabelle_so")
    free = _FreeNames(formula, _isa_functor, reserved=ISABELLE_RESERVED,
                      native_equality=native_equality)
    declarations = _isa_signature(free)
    # a binder shadows a constant of its own spelling inside its scope: it is printed under a
    # name that no declared symbol has. So is the map between two counted sets, whose scope holds
    # both of them, and which none of the binders may capture either.
    taken = declared_names(declarations)
    free.binder = binder_tokens(collect_binders([formula]), taken)
    free.map = dedupe("f", set(taken) | set(free.binder.values()))
    body = _isa(formula, frozenset(), frozenset(), free)
    lines = [
        "(* Direct second-order -> HOL embedding (predicate quantifiers native). *)",
        "(* Standard (full) second-order semantics; SOL validity is NOT *)",
        "(* semi-decidable, so Sledgehammer may fail on a valid lemma. *)",
        f"theory {name}",
        "  imports Main",
        "begin",
        "",
        "typedecl i  \\<comment> \\<open>individuals\\<close>",
    ]
    lines += declarations
    lines.append("")
    lines.append(f"lemma \"{body}\"")
    lines.append("  oops  \\<comment> \\<open>try: by auto / by blast / sledgehammer\\<close>")
    lines.append("")
    lines.append("end")
    return "\n".join(lines) + "\n"
