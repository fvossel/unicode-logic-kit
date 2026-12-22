"""The lambda tools see the whole term, whatever classes it is built of, and reduce in
normal order.

Expected terms are worked out by hand: substitution of the argument for the parameter, the
outermost redex first, and the curried ``(Q)(x)`` read as the call ``Q(x)``.
"""

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.lambda_tools import (
    beta_reduce_step, eliminate_lambdas, has_lambdas, reduce_trace,
)
from unicode_logic_kit.fol.nodes import (
    beta_reduce,
    And, Application, At, Atom, Box, Constant, Contrast, Count, Diamond, Function, Knows, Lambda,
    LambdaVar, Nominal, Not, Number, Quantifier, SecondOrderQuantifier, Until, Variable,
)

X = Variable("x")
A, ALICE = Constant("a"), Constant("alice")
P = LambdaVar("P")
Q = Atom("Q", [])


def applied(body, argument, parameter=P):
    return Application(Lambda(parameter, body), argument)


#: A formula around a formula: one of each kind of node that is neither a classical
#: connective nor a quantifier.
AROUND = {
    "□": Box,
    "◇": Diamond,
    "K_a": lambda f: Knows(A, f),
    "∃≥2": lambda f: Count("ge", Number(2), X, f),
    "Contrast left": lambda f: Contrast(f, Atom("R", [X])),
    "Contrast right": lambda f: Contrast(Atom("R", [X]), f),
    "Until": lambda f: Until(Atom("R", [X]), f),
    "∃P": lambda f: SecondOrderQuantifier("∃", "R", 1, f),
    "@i": lambda f: At(Nominal("i"), f),
    "□ under ∀": lambda f: Quantifier("∀", X, Box(f)),
}


@pytest.mark.parametrize("around", AROUND.values(), ids=AROUND.keys())
def test_a_lambda_is_found_reduced_and_eliminated_under_every_node(around):
    call = Application(P, X)                              # (P)(x) under a λP
    term = applied(around(call), Q)
    assert has_lambdas(around(Application(Q, X)))
    # One contraction gives (Q)(x), which is the call Q(x).
    assert beta_reduce_step(term) == (around(Application(Q, X)), True)
    assert eliminate_lambdas(term) == around(Atom("Q", [X]))
    assert not has_lambdas(eliminate_lambdas(term))


@pytest.mark.parametrize("around", AROUND.values(), ids=AROUND.keys())
def test_a_redex_and_a_stuck_term_under_every_node_are_seen(around):
    redex = Application(Lambda(LambdaVar("y"), Atom("Human", [LambdaVar("y")])), ALICE)
    human = around(Atom("Human", [ALICE]))
    assert beta_reduce_step(around(redex)) == (human, True)
    assert reduce_trace(around(redex)) == [around(redex), human]
    assert beta_reduce_step(human) == (human, False)
    with pytest.raises(ValueError, match="not lambda-free"):
        eliminate_lambdas(around(Application(LambdaVar("f"), A)))


def test_the_parsed_formulas_come_out_as_the_direct_ones():
    modal, plain = MSFLParser(modal=True).parse, MSFLParser().parse
    assert eliminate_lambdas(modal("(λP. □P(x))(Q)")) == modal("□Q(x)")
    assert eliminate_lambdas(plain("(λP. ∃≥2 x P(x))(Q)")) == plain("∃≥2 x Q(x)")


# ---------------------------------------------------------------------------
# Normal order
# ---------------------------------------------------------------------------

def test_the_outermost_redex_goes_first():
    """(λx. (λy. P(x, y))(ann))(bob): the whole term is a redex and holds another one."""
    x, y = LambdaVar("x"), LambdaVar("y")
    ann, bob = Constant("ann"), Constant("bob")
    term = Application(Lambda(x, Application(Lambda(y, Atom("P", [x, y])), ann)), bob)
    first = Application(Lambda(y, Atom("P", [bob, y])), ann)
    assert reduce_trace(term) == [term, first, Atom("P", [bob, ann])]


def test_a_term_with_a_normal_form_reaches_it():
    """(λf. f(Ω))(λz. Q) → (λz. Q)(Ω) → Q: the argument Ω, which reduces to itself for ever,
    is thrown away before it is ever reduced."""
    w, f, z = LambdaVar("w"), LambdaVar("f"), LambdaVar("z")
    half = Lambda(w, Application(w, w))
    omega = Application(half, half)
    constant = Lambda(z, Q)
    term = Application(Lambda(f, Application(f, omega)), constant)
    assert reduce_trace(term) == [term, Application(constant, omega), Q]


def test_the_function_part_is_reduced_until_it_is_a_lambda():
    """((λx. λy. P(x, y))(a))(b): the outer application is no redex yet, its function part
    is one."""
    x, y = LambdaVar("x"), LambdaVar("y")
    b = Constant("b")
    inner = Application(Lambda(x, Lambda(y, Atom("P", [x, y]))), A)
    trace = reduce_trace(Application(inner, b))
    assert trace[1:] == [
        Application(Lambda(y, Atom("P", [A, y])), b), Atom("P", [A, b])]


# ---------------------------------------------------------------------------
# A term is no formula
# ---------------------------------------------------------------------------

HUMAN = Constant("human")          # lower-case: an individual, not the predicate Human


@pytest.mark.parametrize("term", [
    applied(Quantifier("∃", X, And(Application(P, X), Atom("Q", [X]))), HUMAN),
    applied(Not(Application(P, X)), Variable("y")),
    applied(Not(Application(P, X)), Function("f", [A])),
    applied(Box(Application(P, X)), HUMAN),
    applied(And(P, Q), HUMAN),                      # an individual as a proposition
])
def test_an_individual_used_as_a_predicate_is_refused(term):
    with pytest.raises(ValueError, match="stands where a formula is expected"):
        eliminate_lambdas(term)


def test_a_bare_name_is_a_nominal_in_a_modal_formula_only():
    """(λi. ◇i ∧ P(i))(home) says that a world named home is reachable: ◇home. Without a modal
    operator the name can only be an individual, and home ∧ P(home) is no formula."""
    i = LambdaVar("i")
    home = Constant("home")
    assert eliminate_lambdas(applied(And(Diamond(i), Atom("P", [i])), home, i)) == And(
        Diamond(Nominal("home")), Atom("P", [home]))
    with pytest.raises(ValueError, match="'home' denotes an individual"):
        eliminate_lambdas(applied(And(i, Atom("P", [i])), home, i))


def test_one_step_reads_the_name_as_the_full_reduction_does():
    i = LambdaVar("i")
    term = Diamond(applied(i, Constant("home"), i))
    assert reduce_trace(term) == [term, Diamond(Nominal("home"))]
    assert beta_reduce(term) == Diamond(Nominal("home"))


def test_an_applied_function_is_folded_where_a_term_stands():
    """(λf. P(f(x)))(father) is P(father(x)); by itself (λf. f(x))(father) is the term."""
    f = LambdaVar("f")
    father = Constant("father")
    call = Function("father", [X])
    assert eliminate_lambdas(applied(Atom("P", [Application(f, X)]), father, f)) == Atom(
        "P", [call])
    assert eliminate_lambdas(applied(Application(f, X), father, f)) == call
