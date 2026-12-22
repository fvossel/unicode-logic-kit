"""beta_reduce contracts the outermost redex first, and a term without a normal form ends by name."""

import pytest

from unicode_logic_kit.fol._msfl_nodes import beta_eta_normalize
from unicode_logic_kit.fol.lambda_tools import eliminate_lambdas
from unicode_logic_kit.fol.nodes import (
    And, Application, Atom, Constant, Lambda, LambdaVar, Not, Quantifier, ReductionLimitError,
    Variable, beta_reduce,
)


def lam(name, body):
    return Lambda(LambdaVar(name), body)


def app(function, *arguments):
    for argument in arguments:
        function = Application(function, argument)
    return function


F, X, Y, Z, W = (LambdaVar(name) for name in "fxyzw")
Q = Atom("Q", ())
ALICE = Constant("alice")
SELF = lam("w", app(W, W))
OMEGA = app(SELF, SELF)                         # Ω → Ω → …: no normal form
FIRST = lam("x", lam("y", X))                   # λx. λy. x drops its second argument


# Each term has the normal form on the right although a part of it has none: the contraction of the
# outermost redex drops that part. Worked out by hand, one contraction after the other.
@pytest.mark.parametrize("term, normal", [
    (app(lam("z", Q), OMEGA), Q),                                   # the argument itself
    (app(lam("f", app(F, OMEGA)), lam("z", Q)), Q),                 # (λz. Q)(Ω): Ω under the λ first
    (app(FIRST, Q, OMEGA), Q),                                      # (λy. Q)(Ω)
    (app(app(lam("f", lam("x", app(F, app(F, OMEGA)))), lam("z", Q)), ALICE), Q),
    (app(lam("f", app(F, Q, OMEGA)), FIRST), Q),                    # λf. f(Q)(Ω) with FIRST for f
    # the redex stands inside a formula
    (And(Q, app(lam("f", app(F, OMEGA)), lam("z", Not(Q)))), And(Q, Not(Q))),
    (Quantifier("∀", Variable("x"), app(lam("f", app(F, OMEGA)), lam("z", Atom("P", (Variable("x"),))))),
     Quantifier("∀", Variable("x"), Atom("P", (Variable("x"),)))),
])
def test_a_term_that_has_a_normal_form_reaches_it(term, normal):
    assert beta_reduce(term) == normal
    assert eliminate_lambdas(term) == normal
    assert beta_eta_normalize(term) == normal


def test_the_argument_that_is_dropped_may_hold_the_name_of_a_binder():
    # (λf. ∀x f(x)(Ω))(λy. λz. P(y, x)): the free x of the argument is not the bound one, so the
    # binder is renamed, whichever redex goes first.
    x = Variable("x")
    term = app(lam("f", Quantifier("∀", x, app(F, x, OMEGA))),
               lam("y", lam("z", Atom("P", (Y, x)))))
    result = beta_reduce(term)
    assert isinstance(result, Quantifier) and result.variable != x
    assert result.formula == Atom("P", (result.variable, x))


# (λx. ¬x(x))(λx. ¬x(x)) → ¬(the same) → ¬¬(the same) → …, and the two others grow alike.
@pytest.mark.parametrize("term", [
    OMEGA,
    app(lam("x", Not(app(X, X))), lam("x", Not(app(X, X)))),
    app(lam("x", lam("y", app(X, X))), lam("x", lam("y", app(X, X)))),
    app(lam("x", app(LambdaVar("g"), app(X, X))), lam("x", app(LambdaVar("g"), app(X, X)))),
    app(lam("z", Z), OMEGA), app(FIRST, OMEGA, Q),                  # Ω is kept, not dropped
])
def test_a_term_without_one_ends_in_the_documented_error(term):
    with pytest.raises(ReductionLimitError):
        beta_reduce(term)


def test_a_deep_formula_without_a_redex_is_not_blamed_on_a_reduction():
    formula = Q
    for _ in range(5000):
        formula = Not(formula)
    with pytest.raises(RecursionError):
        beta_reduce(formula)
