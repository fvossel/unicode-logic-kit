"""One symbol, one reading: what two spellings of a formula share, every evaluator reads alike.

* ``foo()`` is the constant ``foo`` (:func:`constant_symbol_name`).
* ``P Ⓒ Q`` is true exactly where ``P ∧ Q`` is.
* The bound of a count is the number that is written, however large.
* A predicate bound by ``∀P`` / ``∃P`` is a variable: no vocabulary, and typed by its own binder.
"""

from fractions import Fraction

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.eval.canonical import exact_match
from unicode_logic_kit.eval.generality import minimal_model_size
from unicode_logic_kit.eval.metric_hf import compute_fol_metrics
from unicode_logic_kit.eval.predicate_match import align_symbols, aligned_exact_match
from unicode_logic_kit.eval.validate import validate
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Contrast, Count, Function, Iff, Implies, Not, Number, Quantifier,
    SortedConstant, Variable)
from unicode_logic_kit.prob import ProbFact, ProbProgram, query
from unicode_logic_kit.semantics.free_logic import FreeModel, free_is_valid, free_satisfies
from unicode_logic_kit.semantics.intuitionistic import int_valid
from unicode_logic_kit.semantics.model_eval import evaluate
from unicode_logic_kit.semantics.modelfinder import find_countermodel, find_model
from unicode_logic_kit.semantics.nonmonotonic import minimal_entails
from unicode_logic_kit.semantics.secondorder import satisfies_so, so_is_valid_finite
from unicode_logic_kit.semantics.structures import FiniteStructure
from unicode_logic_kit.semantics.tarski import Structure, satisfies
from unicode_logic_kit.semantics.thirdorder import satisfies_to

X = Variable("x")
FOO, CALL = Constant("foo"), Function("foo", ())


def P(term):
    return Atom("P", (term,))


# P(foo) → P(foo()) is A → A, and foo = foo() is t = t.
SAME = [Implies(P(FOO), P(CALL)), Implies(P(CALL), P(FOO)), Atom("=", (FOO, CALL)),
        Implies(Quantifier("∀", X, P(X)), P(CALL))]


# ---------------------------------------------------------------------------
# A function of no arguments is the constant of its name
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("formula", SAME)
def test_the_two_spellings_of_a_constant_are_one_symbol_to_every_search(formula):
    assert find_countermodel([], formula, max_size=2) is None
    assert so_is_valid_finite(formula, max_size=2) is True
    assert minimal_entails([], formula, max_size=2) is True
    assert find_model([Not(formula)], max_size=2) is None


@pytest.mark.parametrize("policy", ["negative", "positive", "supervaluation"])
def test_the_two_spellings_are_one_term_of_free_logic(policy):
    # P(foo) ↔ P(foo()) is A ↔ A, whether or not foo denotes
    assert free_is_valid(Iff(P(FOO), P(CALL)), policy=policy) is True


def test_the_intuitionistic_search_reads_the_call_as_a_constant():
    assert int_valid(Implies(Quantifier("∀", X, P(X)), P(CALL))) is True
    # one individual that is P says nothing of the others
    assert int_valid(Implies(P(CALL), Quantifier("∀", X, P(X)))) is False


@pytest.mark.parametrize("given", [{"constants": {"foo": 1}}, {"functions": {("foo", 0): {(): 1}}},
                                   {"functions": {("foo", 0): lambda: 1}},
                                   {"constants": {"foo": 1}, "functions": {("foo", 0): {(): 1}}}])
@pytest.mark.parametrize("term", [FOO, CALL, SortedConstant("foo", "S")])
def test_a_structure_may_interpret_the_symbol_in_either_table(given, term):
    # foo is the individual 1, which is P; 0 is not
    structure = Structure((0, 1), predicates={("P", 1): {(1,)}}, sorts={"S": (1,)}, **given)
    assert satisfies(P(term), structure) is True
    assert satisfies(Not(P(term)), structure) is False


def test_two_values_for_one_symbol_are_refused():
    structure = Structure((0, 1), constants={"foo": 0}, functions={("foo", 0): {(): 1}},
                          predicates={("P", 1): {(1,)}})
    model = FreeModel((0, 1), frozenset({0, 1}), {"foo": 0}, {("foo", 0): {(): 1}},
                      {("P", 1): frozenset({(1,)})})
    for term in (FOO, CALL):
        with pytest.raises(ValueError, match="two values"):
            satisfies(P(term), structure)
        with pytest.raises(ValueError, match="two values"):
            free_satisfies(P(term), model)


def test_a_symbol_without_a_value_is_named():
    structure = Structure((0,), predicates={("P", 1): {(0,)}})
    for term in (FOO, CALL):
        with pytest.raises(KeyError, match="'foo' has no interpretation"):
            satisfies(P(term), structure)


def test_the_structure_evaluator_reads_the_constant_and_not_the_predicate_of_that_name():
    # foo is b, which is P. The predicate foo/1 holds of a and says nothing of the constant.
    structure = FiniteStructure(("a", "b"), {("P", 1): {("b",)}, ("foo", 1): {("a",)}},
                                constants={"foo": "b"})
    assert evaluate(P(FOO), structure) is True
    assert evaluate(P(CALL), structure) is True


def test_the_call_of_a_numeral_name_clashes_with_the_numeral():
    # as the constant '1' does: a structure has one entry for the two
    both = And(P(Number(1)), P(Function("1", ())))
    with pytest.raises(NotImplementedError):
        find_model([both], max_size=1)
    with pytest.raises(NotImplementedError):
        satisfies(both, Structure((0,), constants={"1": 0}, predicates={("P", 1): {(0,)}}))


def test_matching_and_sizes_take_the_two_spellings_for_one():
    assert exact_match(P(FOO), P(CALL)) and exact_match(And(P(CALL), P(FOO)), P(FOO))
    assert not exact_match(P(CALL), P(Constant("bar")))
    # renamed as the constant it is, and not into a function of the reference
    assert align_symbols(P(Function("fooo", ())), P(FOO)) == P(CALL)
    assert aligned_exact_match(P(Function("fooo", ())), P(FOO))
    # P(foo) ∧ ¬P(foo()) is A ∧ ¬A; ∃x R(x, foo()) has a model of one individual
    assert minimal_model_size(And(P(FOO), Not(P(CALL))), max_size=2).size is None
    size = minimal_model_size(Quantifier("∃", X, Atom("R", (X, CALL))), max_size=2)
    assert size.size == 1 and set(size.model.constants) == {"foo"}


def test_a_probabilistic_program_has_the_call_among_its_individuals():
    # P(foo()) is the fact P(foo), 1/2, and ∀x (P(x) → Q(x)) carries it to Q(foo)
    program = ProbProgram(facts=[ProbFact(P(CALL), Fraction(1, 2))],
                          rules=[MSFLParser().parse("∀x (P(x) → Q(x))")])
    for goal in (P(FOO), P(CALL), Atom("Q", (FOO,)), Atom("Q", (CALL,)),
                 And(P(FOO), Atom("Q", (CALL,)))):
        assert query(program, goal) == Fraction(1, 2)


# ---------------------------------------------------------------------------
# Contrast, and the bound of a count
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("p", [False, True])
@pytest.mark.parametrize("q", [False, True])
@pytest.mark.parametrize("ask", [satisfies, satisfies_so, satisfies_to])
def test_a_contrast_is_true_where_the_conjunction_is(ask, p, q):
    structure = Structure((0,), predicates={("P", 0): p, ("Q", 0): q})
    assert ask(Contrast(Atom("P", ()), Atom("Q", ())), structure) is (p and q)


def test_the_searches_read_a_contrast():
    contrast = Contrast(Atom("P", ()), Atom("Q", ()))
    assert find_countermodel([contrast], Atom("Q", ()), max_size=1) is None
    assert find_countermodel([Atom("Q", ())], contrast, max_size=1) is not None
    assert minimal_entails([contrast], And(Atom("Q", ()), Atom("P", ())), max_size=1) is True


@pytest.mark.parametrize("op, bound, holds", [
    ("ge", 3_000_000_000, False),           # negative as a 32-bit integer
    ("ge", 2 ** 32 + 1, False), ("eq", 2 ** 32 + 1, False),     # 1 as a 32-bit integer
    ("le", 3_000_000_000, True), ("le", 2 ** 32, True),         # 2 ** 32 is 0
    ("ge", 2, True), ("eq", 2, True), ("ge", 3, False), ("le", 0, True), ("eq", 0, True),
])
def test_a_count_over_two_individuals_is_compared_with_the_number_written(op, bound, holds):
    # 0, 1 or 2 of the two individuals are P; ``holds``: whether one of these counts fits
    pytest.importorskip("clingo")
    from unicode_logic_kit.semantics.asp_models import asp_find_model

    count = Count(op, Number(bound), X, P(X))
    found = asp_find_model([count], size=2)
    assert (found is not None) is holds
    if found is not None:
        assert satisfies(count, found)


# ---------------------------------------------------------------------------
# Bound predicates
# ---------------------------------------------------------------------------

def test_two_binders_of_one_name_are_typed_apart():
    # Pos holds of one property, so the first conjunct is true, and the second is A → A
    formula = third_order("(∃P Pos(P)) ∧ (∀P ∀x ∀y (P(x, y) → P(x, y)))")
    of_the_full_property = Structure((0,), predicates={("Pos", 1): {(frozenset({(0,)}),)}})
    of_none = Structure((0,), predicates={("Pos", 1): set()})
    assert satisfies_to(formula, of_the_full_property) is True
    assert satisfies_to(formula, of_none) is False


def test_a_bound_predicate_takes_no_name_that_the_formula_uses():
    # Bound1 is a free predicate of one place here, and the bound one has two
    formula = third_order("(∃P ∀x ∀y P(x, y)) ∧ Bound1(alice)")
    for extension, value in (({(0,)}, True), (set(), False)):
        assert satisfies_to(formula, Structure((0,), constants={"alice": 0},
                                               predicates={("Bound1", 1): extension})) is value


def third_order(text):
    return MSFLParser(third_order=True).parse(text)


def test_a_bound_predicate_is_no_vocabulary():
    parse = MSFLParser(second_order=True).parse
    report = validate(parse("(∀P (P(alice) → Q(alice))) ∧ (∃P ∀x ∀y P(x, y))"))
    assert report.predicates == ("Q/1",) and report.constants == ("alice",)
    assert report.arity_consistent and not report.arity_conflicts
    # the free P next to the bound one is vocabulary, with its own arity only
    assert validate(parse("P(alice) ∧ (∃P ∀x ∀y P(x, y))")).predicates == ("P/1",)
    # and a real conflict is still one
    assert not validate(parse("P(alice) ∧ P(alice, bob)")).arity_consistent


# ---------------------------------------------------------------------------
# A text that is read only as a higher-order formula
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("prediction, reference", [
    ("Cat(Tom)", "Cat(Tom)"), ("Cat(Tom)", "Cat(tom)"), ("Cat(tom)", "Cat(Tom)"),
    ("∀P P(tom)", "∀P P(tom)"), ("∀x (Dog(x) → Likes(x, Tom))", "Dog(tom)")])
def test_a_higher_order_reading_is_a_parse_failure(prediction, reference):
    # Tom in argument position is a predicate; the constant is written 'Tom'
    scores = compute_fol_metrics([prediction], [reference])
    assert scores["parse_failure_rate"] == 1.0
    assert (scores["equivalence_accuracy"], scores["exact_match"],
            scores["solver_unknown_rate"]) == (0.0, 0.0, 0.0)


@pytest.mark.parametrize("prediction, reference, equivalent", [
    ("Cat('Tom')", "Cat('Tom')", True),
    ("◇P", "¬□¬P", True), ("□P", "◇P", False),              # modal
    ("P ⊗ Q", "Q ⊗ P", True),                                # fuzzy, structural
    ("P □→ Q", "P □→ Q", True),                              # counterfactual
])
def test_a_pair_the_ladder_decides_is_scored(prediction, reference, equivalent):
    scores = compute_fol_metrics([prediction], [reference])
    assert scores["parse_failure_rate"] == 0.0
    assert scores["equivalence_accuracy"] == float(equivalent)
