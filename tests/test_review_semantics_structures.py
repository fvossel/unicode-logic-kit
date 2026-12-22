"""What a structure says about a symbol, read alike by every finite-model evaluator.

The evaluators of first, second and third order, the ASP route and the searches built on them share
one reading of sorts, numerals, bound predicates and sizes. Each expected value is derived by hand
in the comment next to it.
"""

import time

import pytest

from unicode_logic_kit import MSFLParser, SearchTimeout
from unicode_logic_kit.fol._so_nodes import ConflictingArityError
from unicode_logic_kit.fol.nodes import (
    And, Atom, Cardinality, Constant, Count, Implies, Not, Number, PredicateTerm,
    Quantifier, SecondOrderQuantifier, SortedCardinality, SortedCount, SortedQuantifier, Variable)
from unicode_logic_kit.semantics.free_logic import free_find_model
from unicode_logic_kit.semantics.modelfinder import find_model, is_size_exhaustive
from unicode_logic_kit.semantics.secondorder import (
    CandidateBoundExceeded, holds, satisfies_so, so_find_countermodel, so_find_model,
    so_is_valid_finite)
from unicode_logic_kit.semantics.tarski import Structure, models, structure_violations
from unicode_logic_kit.semantics.thirdorder import holds_to, interpretation_count, satisfies_to

x, y = Variable("x"), Variable("y")
alice, bob = Constant("alice"), Constant("bob")
TRUE = Atom("$true", ())

fo = MSFLParser().parse


def P(*args):
    return Atom("P", args)


def ex2(name, arity, body):
    return SecondOrderQuantifier("∃", name, arity, body)


def all2(name, arity, body):
    return SecondOrderQuantifier("∀", name, arity, body)


def size_of(name, comparison, n, sort=None):
    term = (Cardinality(x, Atom(name, (x,))) if sort is None
            else SortedCardinality(x, sort, Atom(name, (x,))))
    return Atom(comparison, (term, Number(n)))


# ---------------------------------------------------------------------------
# A sort is a set.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("universe", [lambda: [1, 1], lambda: (1, 1, 1), lambda: iter([1, 1]), lambda: {1}],
                         ids=["list", "tuple", "iterator", "set"])
def test_a_repeated_element_of_a_sort_is_one_individual(universe):
    s = Structure([1, 1, 2], sorts={"S": universe()})
    assert s.sorts["S"] == (1,)
    assert structure_violations(s) == []
    # S = {1}: one element, so "at least two" fails and "exactly one" holds, for the counting
    # quantifier and for the cardinality.
    assert models(SortedCount("ge", Number(2), x, "S", TRUE), s) is False
    assert models(SortedCount("eq", Number(1), x, "S", TRUE), s) is True
    assert models(Atom("=", (SortedCardinality(x, "S", TRUE), Number(1))), s) is True


def test_a_sort_assigned_later_is_a_set_too():
    s = Structure([1, 2], sorts={"S": [1]})
    s.sorts["S"] = [2, 2]
    assert models(SortedCount("eq", Number(1), x, "S", TRUE), s) is True


# ---------------------------------------------------------------------------
# A predicate bound outside a counting construct is bound inside it.
# ---------------------------------------------------------------------------

EVALUATORS = pytest.mark.parametrize("evaluate", [holds, holds_to], ids=["second", "third"])


@EVALUATORS
@pytest.mark.parametrize("formula, value", [
    # On {0, 1} the unary relations are ∅, {0}, {1}, {0, 1}, of sizes 0, 1, 1, 2.
    (ex2("P", 1, size_of("P", "≥", 1)), True),
    (ex2("P", 1, size_of("P", "=", 2)), True),
    (ex2("P", 1, size_of("P", ">", 2)), False),
    (all2("P", 1, size_of("P", "=", 0)), False),
    (all2("P", 1, size_of("P", "≤", 2)), True),
    (ex2("P", 1, Count("eq", Number(2), x, P(x))), True),
    (all2("P", 1, Count("le", Number(1), x, P(x))), False),
    # ∀P (|P| ≥ 1 → ∃x P(x)), with the binding reaching both sides
    (all2("P", 1, Implies(size_of("P", "≥", 1), Quantifier("∃", x, P(x)))), True),
    # nested: some P has exactly one member z, and |{x : P(x) ∧ |{y : P(y)}| = 1}| is 1 for it
    (ex2("P", 1, Atom("=", (Cardinality(x, And(P(x), Atom("=", (Cardinality(y, P(y)), Number(1))))),
                            Number(1)))), True),
], ids=str)
def test_a_bound_predicate_is_bound_inside_a_cardinality(evaluate, formula, value):
    assert evaluate(formula, Structure([0, 1])) is value


@EVALUATORS
def test_a_bound_predicate_is_bound_inside_a_sorted_cardinality(evaluate):
    # S = {1}: a P that holds of 1 has one member in S, and no P has two.
    s = Structure([0, 1], sorts={"S": [1]})
    assert evaluate(ex2("P", 1, size_of("P", "=", 1, sort="S")), s) is True
    assert evaluate(ex2("P", 1, size_of("P", "≥", 2, sort="S")), s) is False
    assert evaluate(ex2("P", 1, SortedCount("ge", Number(1), x, "S", P(x))), s) is True


def test_the_search_uses_the_same_reading():
    assert so_is_valid_finite(all2("P", 1, size_of("P", "=", 0)), max_size=2) is False
    assert so_find_countermodel(ex2("P", 1, size_of("P", "≥", 1)), max_size=2) is None


# ---------------------------------------------------------------------------
# The checks of a formula as a whole are those of the whole family.
# ---------------------------------------------------------------------------

def _asp(formula, structure):
    pytest.importorskip("clingo")
    from unicode_logic_kit.semantics.asp_models import asp_holds_so
    return asp_holds_so(formula, structure)


FAMILY = pytest.mark.parametrize("evaluate", [
    satisfies_so, holds, satisfies_to, holds_to, _asp,
    lambda f, s: so_find_model(f, max_size=1)],
    ids=["satisfies_so", "holds", "satisfies_to", "holds_to", "asp_holds_so", "so_find_model"])


@FAMILY
def test_a_numeral_and_the_constant_of_its_spelling_are_refused(evaluate):
    # Satisfiable (two different constants), but a structure has one entry '1' for the two.
    formula = And(P(Number(1)), Not(P(Constant("1"))))
    with pytest.raises(NotImplementedError, match="number 1 and the constant '1'"):
        evaluate(formula, Structure([1, 2], constants={"1": 1}))


@FAMILY
def test_a_quantifier_over_the_name_of_a_sort_is_refused(evaluate):
    # A sort and its predicate are one symbol: "some x in Human is not in Human" is false.
    formula = ex2("Human", 1, SortedQuantifier("∃", x, "Human", Not(Atom("Human", (x,)))))
    with pytest.raises(NotImplementedError, match="name of a sort"):
        evaluate(formula, Structure([0, 1], sorts={"Human": [0, 1]}))


# ---------------------------------------------------------------------------
# A bound predicate variable belongs to its quantifier.
# ---------------------------------------------------------------------------

def test_a_bound_predicate_is_typed_by_its_quantifier():
    subsets = [frozenset(), frozenset({(0,)}), frozenset({(1,)}), frozenset({(0,), (1,)})]
    s = Structure([0, 1], constants={"alice": 0}, predicates={("Pos", 1): {(r,) for r in subsets}})
    everything = lambda name: all2(name, 1, Atom("Pos", (PredicateTerm(name),)))
    edge = ex2("P", 2, Quantifier("∃", x, Quantifier("∃", y, P(x, y))))
    # Pos holds of every property, and some binary relation is not empty.
    assert holds_to(And(everything("Q"), edge), s) is True
    assert holds_to(And(everything("P"), edge), s) is True
    # Pos fails for one property: the first conjunct is false, whatever its variable is called.
    s.predicates[("Pos", 1)] = {(r,) for r in subsets[1:]}
    assert holds_to(And(everything("Q"), edge), s) is False
    assert holds_to(And(everything("P"), edge), s) is False


def test_the_third_order_evaluator_reads_what_the_second_order_one_reads():
    s = Structure([0, 1], constants={"alice": 0})
    formula = And(ex2("P", 1, P(alice)), ex2("P", 2, Quantifier("∃", x, P(x, alice))))
    assert holds(formula, s) is True
    assert holds_to(formula, s) is True


def test_a_variable_used_at_another_arity_than_its_quantifier_declares_is_refused():
    with pytest.raises(ConflictingArityError, match="P"):
        holds_to(ex2("P", 1, P(alice, alice)), Structure([0], constants={"alice": 0}))


# ---------------------------------------------------------------------------
# Identity never becomes a table that no structure holds.
# ---------------------------------------------------------------------------

def test_identity_between_properties_is_coextension():
    F, G, R = PredicateTerm("F"), PredicateTerm("G"), PredicateTerm("R")
    s = Structure([0, 1], predicates={("F", 1): {(0,)}, ("G", 1): {(0,)}, ("H", 1): {(1,)}})
    uses = And(Atom("F", (x,)), And(Atom("G", (x,)), Atom("H", (x,))))
    typed = lambda f: And(f, Quantifier("∀", x, Implies(uses, uses)))
    assert holds_to(typed(Atom("=", (F, F))), s) is True
    assert holds_to(typed(Atom("≠", (F, F))), s) is False
    assert holds_to(typed(Atom("=", (F, G))), s) is True            # both {0}
    assert holds_to(typed(Atom("=", (F, PredicateTerm("H")))), s) is False      # {0} and {1}
    assert holds_to(typed(Atom("≠", (F, PredicateTerm("H")))), s) is True
    assert holds_to(all2("G", 1, Atom("=", (G, G))), s) is True
    # ∀G ∀H (G = H) fails: ∅ and {0} are two properties.
    assert holds_to(all2("G", 1, all2("H", 1, Atom("=", (G, PredicateTerm("H"))))), s) is False
    with pytest.raises(NotImplementedError, match="identity"):
        holds_to(Atom("=", (F, Number(0))), s)
    # R is binary: the empty unary and the empty binary relation are not one thing.
    with pytest.raises(NotImplementedError, match="identity"):
        holds_to(And(Atom("=", (F, R)), Atom("R", (Number(0), Number(1)))), s)


# ---------------------------------------------------------------------------
# A bound is compared without building the number.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("size", [6, 14, 45, 200])
def test_an_enumeration_far_above_the_bound_is_refused_by_name(size):
    formula = all2("Pos", 1, ex2("G", 1, And(Atom("Pos", (PredicateTerm("G"),)),
                                             Atom("G", (Number(0),)))))
    with pytest.raises(ValueError, match="MAX_INTERPRETATIONS"):
        holds_to(formula, Structure(range(size)))


def test_the_size_of_a_tower_compares_as_larger_than_any_bound():
    # Two elements, one property slot: 2 ** 2 properties, 2 ** 4 sets of them.
    assert interpretation_count((("p", 1),), 2) == 16
    assert interpretation_count((("p", 1),), 14) == 2 ** 2 ** 14
    assert interpretation_count((("p", 1),), 45) > 10 ** 1000
    assert interpretation_count((("p", 3), "i"), 100) > 10 ** 1000


def test_a_relation_of_many_places_is_refused_or_skipped():
    constants = tuple(Constant("alice") for _ in range(9))
    with pytest.raises(ValueError, match=r"2 \*\* \(100 \*\* 9\)"):
        holds(all2("P", 9, P(*constants)), Structure(range(100), constants={"alice": 0}))
    wide = P(*(Constant("alice") for _ in range(50)))
    contradiction = And(wide, Not(wide))
    # One element: two interpretations, both searched. Two elements: 2 ** (2 ** 50).
    assert is_size_exhaustive([contradiction], 1) and not is_size_exhaustive([contradiction], 2)
    assert find_model([contradiction]) is None
    assert free_find_model(contradiction) is None
    with pytest.raises(CandidateBoundExceeded) as caught:
        so_find_model(contradiction)
    assert caught.value.size == 2 and caught.value.candidates > caught.value.max_candidates


# ---------------------------------------------------------------------------
# The ASP route reads the structure as the evaluator does.
# ---------------------------------------------------------------------------

def asp_agrees(formula, structure, value):
    pytest.importorskip("clingo")
    from unicode_logic_kit.semantics.asp_models import asp_holds_so
    assert holds(formula, structure) is value
    assert asp_holds_so(formula, structure) is value


@pytest.mark.parametrize("member, value", [(0, True), (1, False)])
def test_the_asp_route_reads_a_sort_as_its_predicate(member, value):
    s = Structure((0, 1), constants={"alice": member}, sorts={"Human": (0,)})
    asp_agrees(ex2("X", 1, And(Atom("X", (alice,)), Atom("Human", (alice,)))), s, value)
    # every X that holds of everything: Human(alice) alone decides
    asp_agrees(all2("X", 1, Implies(Quantifier("∀", x, Atom("X", (x,))), Atom("Human", (alice,)))),
               s, value)


@pytest.mark.parametrize("numeral", [7, 2.5])
def test_the_asp_route_reads_a_numeral_as_its_value(numeral):
    s = Structure((7, 2.5))
    asp_agrees(ex2("X", 1, Atom("X", (Number(numeral),))), s, True)
    asp_agrees(all2("X", 1, Atom("X", (Number(numeral),))), s, False)


def test_a_constant_named_like_a_number_is_no_number():
    pytest.importorskip("clingo")
    from unicode_logic_kit.semantics.asp_models import asp_holds_so
    formula = ex2("X", 1, Atom("X", (Constant("7"),)))
    with pytest.raises(KeyError):
        holds(formula, Structure((7, 2)))
    with pytest.raises(ValueError, match="constant '7' has no interpretation"):
        asp_holds_so(formula, Structure((7, 2)))
    asp_agrees(formula, Structure((7, 2), constants={"7": 2}), True)


def test_the_time_limit_of_an_asp_search_reaches_the_grounding():
    pytest.importorskip("clingo")
    from unicode_logic_kit.semantics.asp_models import asp_find_model
    # Seven variables over seven elements: 7 ** 7 = 823543 instances of each subformula, more than
    # ten seconds in one call into C.
    names = [f"x{i}" for i in range(7)]
    text = " ∧ ".join(f"R({a}, {b})" for a, b in zip(names, names[1:]))
    formula = fo("".join(f"∀{n} " for n in names) + f"({text})")
    start = time.perf_counter()
    with pytest.raises(SearchTimeout):
        asp_find_model([formula], size=7, timeout=300)
    assert time.perf_counter() - start < 3


def test_the_time_limit_does_not_change_the_models_of_an_asp_search():
    pytest.importorskip("clingo")
    from unicode_logic_kit.semantics.asp_models import asp_find_model, asp_minimal_models
    # T holds of every triple with first element c and of no other; at size 2, with c free, that is
    # one minimal model for each of the two values of c.
    premise = fo("∀x ∀y ∀z (T(x, y, z) ↔ x = carol)")
    without = asp_minimal_models([premise], size=2)
    limited = asp_minimal_models([premise], size=2, timeout=60000)
    tables = lambda found: sorted((s.constants["carol"], sorted(s.predicates[("T", 3)])) for s in found)
    assert tables(without) == tables(limited) == [
        (c, [(c, a, b) for a in (0, 1) for b in (0, 1)]) for c in (0, 1)]
    f = fo("∀x ∀y ∀z g(x, y, z) = x")
    assert models(f, asp_find_model([f], size=2, timeout=60000))
