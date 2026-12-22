"""Truth-value gaps: which occurrences are one ground atom, and what a countermodel is.

Every expected value is derived by hand from the completions named in the comment.
"""

import pytest

from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Function, Iff, Implies, Not, Number, Or, Quantifier, Variable)
from unicode_logic_kit.semantics.free_logic import (
    FreeModel, free_countermodel, free_entails, free_find_model, free_is_valid, free_satisfies)

x, y = Variable("x"), Variable("y")
a, b, c, e = (Constant(n) for n in "abce")
POLICIES = pytest.mark.parametrize("policy", ["negative", "positive", "supervaluation"])


def P(*args):
    return Atom("P", args)


def E(term):
    return Atom("E!", (term,))


def eq(s, t):
    return Atom("=", (s, t))


def forall(v, body):
    return Quantifier("∀", v, body)


#: One object, 0, which exists and which a, b, c and the numeral 1 denote; f is undefined at 0 and
#: g maps it to itself; e denotes nothing.
ONE = FreeModel(outer=(0,), existing=frozenset({0}), constants={"a": 0, "b": 0, "c": 0, "1": 0},
                functions={("g", 1): {(0,): 0}})
g = lambda t: Function("g", (t,))
f = lambda t: Function("f", (t,))


@POLICIES
@pytest.mark.parametrize("formula", [
    Implies(And(forall(x, P(x, e)), E(c)), P(c, e)),        # x := 0 is the object of c
    Implies(eq(a, b), Iff(P(a, e), P(b, e))),
    Implies(P(g(a), e), P(b, e)),                           # g(a) denotes the object of b
    Implies(P(Number(1), e), P(a, e)),
    Implies(P(f(a), a), P(f(b), b)),                        # f is undefined at 0 either way
    Implies(P(f(g(a))), P(f(b))),
    Implies(Quantifier("∃", x, P(x, e)), P(a, e)),          # 0 is the only existing object
], ids=str)
def test_one_ground_atom_has_one_truth_value_however_it_is_written(formula, policy):
    # The only atom without a value is P(0, e) (or P(f(0), 0), P(f(0))): both of its completions
    # make the formula true.
    assert free_satisfies(formula, ONE, policy=policy) is True


@pytest.mark.parametrize("formula, assignment", [
    (Or(P(x), Not(P(y))), {}),                      # two variables without a value
    (Or(P(x), Not(P(y))), {"x": 0}),                # P(0) is false, and P(y) may be true
    (Or(P(Constant("d")), Not(P(e))), {}),          # two constants without a referent
    (Or(P(f(a)), Not(P(f(e)))), {}),                # f at 0, and f of nothing
    (Or(P(x), Not(P(Constant("x")))), {}),          # a variable and a constant of one spelling
], ids=str)
def test_different_terms_without_a_referent_are_different_atoms(formula, assignment):
    # The first atom false and the second true is a completion, and it makes the disjunction false.
    assert free_satisfies(formula, ONE, assignment, policy="supervaluation") is False


@pytest.mark.parametrize("same", [P(x), P(e), P(f(e))], ids=str)
def test_an_atom_without_a_value_is_still_one_atom(same):
    assert free_satisfies(Or(same, Not(same)), ONE, policy="supervaluation") is True


# ---------------------------------------------------------------------------
# A countermodel is a model in which the formula is not true.
# ---------------------------------------------------------------------------

NOT_SELF = Not(eq(c, c))        # true exactly where c denotes nothing


def test_a_gap_refutes_an_entailment():
    # Where c denotes nothing the premise is true, and P(c) and ¬P(c) are gaps, so neither follows.
    for conclusion in (P(c), Not(P(c))):
        assert free_entails([NOT_SELF], conclusion, policy="supervaluation") is False
    # What is true in every completion does follow.
    assert free_entails([NOT_SELF], Or(P(c), Not(P(c))), policy="supervaluation") is True
    # Without gaps ¬P(c) is true there (an atom about nothing is false), and P(c) is not.
    for policy in ("negative", "positive"):
        premise = NOT_SELF if policy == "negative" else Not(E(c))
        assert free_entails([premise], Not(P(c)), policy=policy) is (policy == "negative")
        assert free_entails([premise], P(c), policy=policy) is False


@pytest.mark.parametrize("formula", [Or(eq(c, c), P(c)), Implies(P(c), Quantifier("∃", x, P(x)))],
                         ids=str)
def test_a_countermodel_is_a_model_that_does_not_satisfy_the_formula(formula):
    # c without a referent: c = c is false and P(c) a gap; ∃x P(x) may be false where P(c) is a gap.
    model = free_countermodel(formula, policy="supervaluation")
    assert model is not None
    assert free_satisfies(formula, model, policy="supervaluation") is False
    assert free_is_valid(formula, policy="supervaluation") is False


@POLICIES
def test_the_search_and_the_evaluator_agree_on_every_small_question(policy):
    formulas = [P(c), Not(P(c)), eq(c, c), NOT_SELF, E(c), Or(P(c), Not(P(c))), And(P(c), E(c)),
                Implies(forall(x, P(x)), P(c)), Implies(And(forall(x, P(x)), E(c)), P(c))]
    # All models over one object: it exists or not, c denotes it or nothing, P holds of it or not.
    models = [FreeModel(outer=(0,), existing=existing, constants=constants,
                        predicates={("P", 1): extension})
              for existing in (frozenset(), frozenset({0}))
              for constants in ({}, {"c": 0})
              for extension in (frozenset(), frozenset({(0,)}))]
    true_in = {f: [free_satisfies(f, m, policy=policy) for m in models] for f in formulas}
    for premise in formulas:
        assert (free_find_model(premise, max_size=1, policy=policy) is not None) == any(true_in[premise])
        assert free_is_valid(premise, max_size=1, policy=policy) == all(true_in[premise])
        for conclusion in formulas:
            follows = all(q or not p for p, q in zip(true_in[premise], true_in[conclusion]))
            assert free_entails([premise], conclusion, max_size=1, policy=policy) is follows
