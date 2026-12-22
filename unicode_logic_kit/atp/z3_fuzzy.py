"""Łukasiewicz fuzzy SAT / validity via Z3 reals.

Decides propositional Łukasiewicz formulas by encoding them into Z3 with one
``Real`` variable per distinct ground atom, each constrained to the unit
interval [0, 1]. The truth *degree* of a formula is built as a piecewise-linear
Z3 ``Real`` expression using ``z3.If`` for the min / max / clamp operations.

Atom semantics over [0, 1]:

* ``LukNegation``        ¬a       = 1 − a
* ``WeakConjunction``    a ∧ b    = min(a, b)
* ``WeakDisjunction``    a ∨ b    = max(a, b)
* ``StrongConjunction``  a ⊗ b    = max(0, a + b − 1)
* ``StrongDisjunction``  a ⊕ b    = min(1, a + b)
* ``LukImplication``     a → b    = min(1, 1 − a + b)
* ``LukEquivalence``     a ↔ b    = 1 − |a − b|

An individual quantifier is grounded over a ``domain`` (``sort_universes``) of constant
names into a finite weak ∧ / ∨; without one it is refused. A predicate quantifier
(``∀P`` / ``∃P``) is the infimum / supremum over the fuzzy interpretations of its
predicate and is stated in the arithmetic itself
(:mod:`~unicode_logic_kit.atp.z3_fuzzy_kripke`): ``∀P (P ⊕ ¬P)`` is valid, ``∀P (P ∨ ¬P)``
is not (its degree is ``1/2``). A modal operator has no reading under one valuation and
is refused with a pointer to
:func:`~unicode_logic_kit.atp.z3_fuzzy_kripke.fuzzy_modal_search`.

An atom is a letter named by the text it prints as (a sorted constant ``c:S`` is the
constant ``c``). A third-order atom (``Pos(G)``) is such a letter too: the property is
taken by name, so a formula reported valid is valid whatever ``Pos`` is, and a model
may give ``Pos(G)`` and ``Pos(H)`` different degrees where ``G`` and ``H`` agree. A
comparison atom (``a = a``, ``1 < 2``) has no Łukasiewicz degree and is
refused by name, exactly as :func:`~unicode_logic_kit.semantics.fuzzy.evaluate` refuses it,
and so are two different atoms that print alike.

Public API:
    fuzzy_is_satisfiable(formula, threshold=1.0, strict=False, timeout=10000)
    fuzzy_is_valid(formula, timeout=10000)
    fuzzy_get_model(formula, threshold=1.0, timeout=10000)
"""

from fractions import Fraction

from typing import Optional

from z3 import Solver, Real, RealVal, If, And as Z3And, sat, unsat

from ..fol._atom_keys import AtomKeys, atom_key
from ..fol._free_parameters import free_parameter_names
from ..fol import _hybrid_nodes, _modal_nodes
from ..fol.nodes import (
    Node, Atom,
    Quantifier, SortedQuantifier, SecondOrderQuantifier,
    LukNegation, WeakConjunction, WeakDisjunction,
    StrongConjunction, StrongDisjunction,
    LukImplication, LukEquivalence,
)
from ..fol._truth_constants import truth_value as _truth_value


# =========================
# Z3 helpers
# =========================

def _z3_min(a, b):
    """min(a, b) as a Z3 expression."""
    return If(a <= b, a, b)


def _z3_max(a, b):
    """max(a, b) as a Z3 expression."""
    return If(a >= b, a, b)


def _z3_tnorm_ops(tnorm: str) -> dict:
    """Z3 builders for the strong connectives of ``tnorm``.

    Only the **piecewise-linear** t-norms are deciders here: Łukasiewicz and Gödel
    encode into linear real arithmetic (with ``If``), which Z3 decides completely.
    The product t-norm needs nonlinear arithmetic (``x·y`` / ``y/x``) that Z3 cannot
    decide completely, so it is rejected with a pointer to the evaluator.
    """
    one, zero = RealVal(1), RealVal(0)
    if tnorm == "lukasiewicz":
        return {
            "neg": lambda a: one - a,
            "sconj": lambda a, b: _z3_max(zero, a + b - one),
            "sdisj": lambda a, b: _z3_min(one, a + b),
            "impl": lambda a, b: _z3_min(one, one - a + b),
        }
    if tnorm == "godel":
        return {
            "neg": lambda a: If(a <= zero, one, zero),
            "sconj": _z3_min,
            "sdisj": _z3_max,
            "impl": lambda a, b: If(a <= b, one, b),
        }
    if tnorm == "product":
        raise NotImplementedError(
            "z3_fuzzy: the product t-norm needs nonlinear real arithmetic (x·y, y/x) "
            "that Z3 cannot decide completely; use semantics.fuzzy.evaluate(..., "
            "tnorm='product') for evaluation, or the lukasiewicz / godel deciders.")
    raise ValueError(f"z3_fuzzy: unknown t-norm {tnorm!r} (use lukasiewicz / godel).")


# =========================
# Atom collection & degree encoding
# =========================

def _collect_atoms(formula: Node, atom_vars: dict, keys: Optional[AtomKeys] = None) -> None:
    """Populate atom_vars: {atom-key -> z3 Real} for every ground atom in formula.

    The key is the atom's text with every constant written by its bare name (``atom_key``,
    a sorted constant ``c:S`` read as the
    constant ``c``) so two structurally identical ground atoms share a single Z3
    variable. Mutates atom_vars in place (it is private working state owned by the
    caller, never a user input). ``keys`` records the atom behind every key of one problem
    and refuses two different atoms that print alike. A comparison atom is refused, as
    the evaluator refuses it.
    """
    if isinstance(formula, (Quantifier, SortedQuantifier)):
        raise NotImplementedError(
            "z3_fuzzy handles propositional (quantifier-free) Łukasiewicz "
            "formulas only. Ground the quantifier(s) into a finite "
            "conjunction/disjunction over the domain first, then decide the "
            "resulting propositional formula."
        )
    if isinstance(formula, Atom):
        if _truth_value(formula) is not None:
            return          # `$true` / `$false` are the degrees 1 and 0, not variables
        from ..semantics.fuzzy import _reject_comparison_atom
        _reject_comparison_atom(formula, "the fuzzy decider")
        key = atom_key(formula) if keys is None else keys.key(formula)
        if key not in atom_vars:
            atom_vars[key] = Real(f"fuzzy!{key}")
        return
    if isinstance(formula, LukNegation):
        _collect_atoms(formula.formula, atom_vars, keys)
        return
    if isinstance(formula, (WeakConjunction, WeakDisjunction,
                            StrongConjunction, StrongDisjunction,
                            LukImplication, LukEquivalence)):
        _collect_atoms(formula.left, atom_vars, keys)
        _collect_atoms(formula.right, atom_vars, keys)
        return
    if type(formula).__module__ in (_modal_nodes.__name__, _hybrid_nodes.__name__):
        raise TypeError(
            f"z3_fuzzy: {type(formula).__name__} is a modal operator, and a modal formula "
            "has a degree at a world of a model, not under one valuation of its atoms. "
            "Search the fuzzy Kripke models for a countermodel with "
            "atp.z3_fuzzy_kripke.fuzzy_modal_search."
        )
    raise TypeError(
        f"z3_fuzzy: unsupported node type {type(formula).__name__}. "
        "Expected a propositional Łukasiewicz formula (parse with "
        "MSFLParser(fuzzy=True))."
    )


def _degree(formula: Node, atom_vars: dict, ops: dict):
    """Return a Z3 Real expression for the fuzzy degree of formula under ``ops``.

    atom_vars must already map every ground atom to its Z3 Real (see
    _collect_atoms); ``ops`` are the t-norm's strong-connective builders (see
    :func:`_z3_tnorm_ops`). The weak ∧/∨ are min/max regardless. Pure function over
    the AST: never mutates its inputs.
    """
    if isinstance(formula, Atom):
        constant = _truth_value(formula)
        if constant is not None:
            return RealVal(1 if constant else 0)
        return atom_vars[atom_key(formula)]

    if isinstance(formula, LukNegation):
        return ops["neg"](_degree(formula.formula, atom_vars, ops))

    if isinstance(formula, WeakConjunction):
        return _z3_min(_degree(formula.left, atom_vars, ops),
                       _degree(formula.right, atom_vars, ops))

    if isinstance(formula, WeakDisjunction):
        return _z3_max(_degree(formula.left, atom_vars, ops),
                       _degree(formula.right, atom_vars, ops))

    if isinstance(formula, StrongConjunction):
        a = _degree(formula.left, atom_vars, ops)
        b = _degree(formula.right, atom_vars, ops)
        return ops["sconj"](a, b)

    if isinstance(formula, StrongDisjunction):
        a = _degree(formula.left, atom_vars, ops)
        b = _degree(formula.right, atom_vars, ops)
        return ops["sdisj"](a, b)

    if isinstance(formula, LukImplication):
        a = _degree(formula.left, atom_vars, ops)
        b = _degree(formula.right, atom_vars, ops)
        return ops["impl"](a, b)

    if isinstance(formula, LukEquivalence):
        a = _degree(formula.left, atom_vars, ops)
        b = _degree(formula.right, atom_vars, ops)
        # biconditional = min(a → b, b → a), uniform across t-norms.
        return _z3_min(ops["impl"](a, b), ops["impl"](b, a))

    if isinstance(formula, (Quantifier, SortedQuantifier)):
        raise NotImplementedError(
            "z3_fuzzy: a quantifier reached the encoder ungrounded — pass "
            "domain=/sort_universes= so it is grounded into a finite ∧/∨ first."
        )

    raise TypeError(
        f"z3_fuzzy: unsupported node type {type(formula).__name__}. "
        "Expected a propositional Łukasiewicz formula (parse with "
        "MSFLParser(fuzzy=True))."
    )


def degree_expr(formula: Node, tnorm: str = "lukasiewicz",
                domain=None, sort_universes=None, below_one: bool = False):
    """Build the Z3 degree expression and unit-interval constraints for formula.

    Returns a triple ``(expr, constraints, atom_vars)`` where:

    * ``expr`` is a Z3 ``Real`` expression for the formula's truth degree under
      the chosen ``tnorm`` (``"lukasiewicz"`` or ``"godel"``),
    * ``constraints`` is a list of ``0 <= v`` and ``v <= 1`` bounds, one pair
      per distinct ground atom, and for a formula with a predicate quantifier the
      constraint that defines the degree of each (an infimum or supremum),
    * ``atom_vars`` maps each atom key (``atom_key``: every constant by its bare name) to its Z3
      ``Real`` variable; the atoms of a bound predicate are not among them.

    A formula with a predicate quantifier (``∀P`` / ``∃P``) is encoded by
    :func:`~unicode_logic_kit.atp.z3_fuzzy_kripke.second_order_degree_expr`, which also
    refuses bound predicates applied to two different terms that are not both names of
    ``domain`` / ``sort_universes``. ``below_one=True`` asks, for such a formula, for a
    term that can be below 1 exactly when the degree can, which is what a validity check
    needs and costs fewer quantifiers; for every other formula it changes nothing.

    A quantified formula is first **grounded** over ``domain`` (unsorted ∀x/∃x) and
    ``sort_universes`` (sorted quantifiers) into a finite weak ∧/∨, so quantified
    fuzzy validity / satisfiability becomes decidable. Without the matching universe
    a quantifier raises ``ValueError``.

    A variable that is free in a quantified formula is a parameter (one element of the
    domain), and a degree expression for a parameter would have to range over its
    assignments; this decider has no such reading, so it refuses the formula by name
    (``NotImplementedError``): bind the variable with a quantifier or write a constant of
    the domain. A comparison atom (``a = a``, ``1 < 2``) is refused with ``TypeError``, as
    :func:`~unicode_logic_kit.semantics.fuzzy.evaluate` refuses it, and so are two different
    atoms that print alike (the numeral ``1`` and a constant named ``1``) with
    ``NotImplementedError``. A sorted constant ``c:S`` is the constant ``c``: one key.
    """
    ops = _z3_tnorm_ops(tnorm)
    if formula.count(SecondOrderQuantifier):
        from .z3_fuzzy_kripke import second_order_degree_expr
        return second_order_degree_expr(formula, tnorm, domain, sort_universes, below_one)
    if formula.count(Quantifier) or formula.count(SortedQuantifier):
        parameters = free_parameter_names([formula])
        if parameters:
            raise NotImplementedError(
                f"z3_fuzzy: the variable(s) {list(parameters)} are free in a quantified "
                "formula. A free variable is a parameter, one unknown element of the domain, "
                "and deciding it would take the formula under every assignment of the "
                "domain's elements to it; this decider has no such reading and would "
                "answer about another formula. Bind the variable with a quantifier, or "
                "write a constant of the domain in its place.")
        from ..semantics.fuzzy import check_sorted_constants, ground_quantifiers
        check_sorted_constants(formula, sort_universes, "z3_fuzzy")
        formula = ground_quantifiers(formula, domain=domain, sort_universes=sort_universes)
    atom_vars: dict = {}
    _collect_atoms(formula, atom_vars, AtomKeys("z3_fuzzy"))
    expr = _degree(formula, atom_vars, ops)
    constraints = []
    for v in atom_vars.values():
        constraints.append(v >= RealVal(0))
        constraints.append(v <= RealVal(1))
    return expr, constraints, atom_vars


# =========================
# Internal numeric helpers
# =========================

def _to_fraction(threshold) -> Fraction:
    """The exact value of ``threshold`` as a rational: the bound of the question that is asked.

    A float is the decimal number it is written as (``0.1`` is 1/10, not the binary fraction the
    float stores); every other number is itself. Nothing is rounded: a bound that moved, however
    little, would be another question.
    """
    return Fraction(repr(float(threshold))) if isinstance(threshold, float) else Fraction(threshold)


def _rng_value(model, var):
    """Read a Z3 Real assignment as an exact Python Fraction.

    Z3 may leave a variable unconstrained (don't-care); model.eval with
    completion fills such a variable with a concrete rational so the returned
    degree map is always total.
    """
    val = model.eval(var, model_completion=True)
    num = val.numerator_as_long()
    den = val.denominator_as_long()
    return Fraction(num, den)


# =========================
# Public API
# =========================

def fuzzy_is_satisfiable(formula: Node, threshold: float = 1.0,
                         strict: bool = False, timeout: int = 10000,
                         tnorm: str = "lukasiewicz",
                         domain=None, sort_universes=None) -> bool:
    """Return True iff some atom-valuation makes the degree reach the threshold.

    With ``strict=False`` (default) the requirement is ``degree >= threshold``;
    with ``strict=True`` it is ``degree > threshold``, both exactly: a float threshold is
    the decimal number it is written as, and a ``Fraction`` is itself. Each ground atom ranges
    over [0, 1]. A Z3 ``unknown`` result (e.g. on timeout) returns False.

    ``tnorm`` selects the strong-connective semantics (``"lukasiewicz"`` / ``"godel"``);
    a quantified formula is grounded over ``domain`` / ``sort_universes`` first.
    """
    expr, constraints, _ = degree_expr(formula, tnorm, domain, sort_universes)
    thr = RealVal(_to_fraction(threshold))

    solver = Solver()
    solver.set("timeout", timeout)
    solver.set("random_seed", 42)
    solver.add(Z3And(*constraints) if constraints else True)
    solver.add(expr > thr if strict else expr >= thr)
    return solver.check() == sat


def fuzzy_is_valid(formula: Node, timeout: int = 10000,
                   tnorm: str = "lukasiewicz",
                   domain=None, sort_universes=None) -> bool:
    """Return True iff the formula has degree 1 under every atom-valuation.

    Checks validity by asserting ``degree < 1`` together with the [0, 1] atom
    bounds: if that is unsatisfiable, no valuation drops the degree below 1, so
    the formula is valid. A Z3 ``unknown`` result returns False.

    ``tnorm`` selects the strong-connective semantics (``"lukasiewicz"`` / ``"godel"``);
    a quantified formula is grounded over ``domain`` / ``sort_universes`` first.
    """
    expr, constraints, _ = degree_expr(formula, tnorm, domain, sort_universes, below_one=True)

    solver = Solver()
    solver.set("timeout", timeout)
    solver.set("random_seed", 42)
    solver.add(Z3And(*constraints) if constraints else True)
    solver.add(expr < RealVal(1))
    return solver.check() == unsat


def fuzzy_get_model(formula: Node, threshold: float = 1.0,
                    timeout: int = 10000, tnorm: str = "lukasiewicz",
                    domain=None, sort_universes=None):
    """Return an atom->degree assignment reaching the threshold, or None.

    On success the returned dict maps each ground-atom key (its text with every constant
    written by its bare name, ``atom_key``) to a float degree in [0, 1], plus a ``'degree'`` entry
    giving the formula's resulting degree. Returns None if no valuation reaches
    the threshold (``degree >= threshold``) or Z3 cannot decide within timeout.

    ``tnorm`` selects the strong-connective semantics (``"lukasiewicz"`` / ``"godel"``);
    a quantified formula is grounded over ``domain`` / ``sort_universes`` first.

    Raises:
        NotImplementedError: the formula has an atom whose key is ``'degree'``, the key the
            model reports the formula's own degree under (the entry would be one key for two
            meanings); and every refusal of :func:`degree_expr`.
    """
    expr, constraints, atom_vars = degree_expr(formula, tnorm, domain, sort_universes)
    if "degree" in atom_vars:
        raise NotImplementedError(
            "z3_fuzzy: the formula has the atom 'degree', which is also the key under which "
            "fuzzy_get_model reports the formula's own degree, so the model would hold one "
            "entry for two meanings. Rename the atom.")
    thr = RealVal(_to_fraction(threshold))

    solver = Solver()
    solver.set("timeout", timeout)
    solver.set("random_seed", 42)
    solver.add(Z3And(*constraints) if constraints else True)
    solver.add(expr >= thr)
    if solver.check() != sat:
        return None

    model = solver.model()
    result = {key: float(_rng_value(model, var))
              for key, var in atom_vars.items()}
    result["degree"] = float(_rng_value(model, expr))
    return result
