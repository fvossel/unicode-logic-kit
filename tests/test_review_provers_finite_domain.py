"""The two finite-domain backends read a problem alike, and their time limit covers the whole search.

clingo is an optional package and MiniZinc an external program, so the texts the two backends write
are tested without them, and the verdicts where they are installed.
"""

import time

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.atp import clingo_backend, minizinc_backend
from unicode_logic_kit.atp.clingo_backend import ClingoBackend, clingo_available, to_asp
from unicode_logic_kit.atp.finite_domain import (
    FiniteDomainProblem, bound_at_size, lower_msfol, with_order_relations,
)
from unicode_logic_kit.atp.minizinc_backend import MinizincBackend, minizinc_available, to_minizinc
from unicode_logic_kit.fol.nodes import (
    And, Atom, Cardinality, Constant, Contrast, Count, Not, Number, Quantifier, SortedCardinality,
    SortedConstant, SortedCount, SortedQuantifier, Variable, WeakDisjunction,
)
from unicode_logic_kit.fol.signature import Signature

X, Y, A, B = Variable("x"), Variable("y"), Constant("a"), Constant("b")
HUGE = 3_000_000_000        # more than a signed 32-bit integer holds
parse = MSFLParser().parse

needs_clingo = pytest.mark.skipif(not clingo_available(), reason="clingo is not installed")
needs_minizinc = pytest.mark.skipif(not minizinc_available(), reason="MiniZinc is not installed")
BACKENDS = [pytest.param(ClingoBackend, marks=needs_clingo, id="clingo"),
            pytest.param(MinizincBackend, marks=needs_minizinc, id="minizinc")]


# --- the bound of a count ---------------------------------------------------------------------------

def test_a_bound_beyond_the_domain_compares_like_the_next_one():
    compare = [lambda c, n: c >= n, lambda c, n: c <= n, lambda c, n: c == n, lambda c, n: c < n, lambda c, n: c > n]
    for size in (1, 2, 5):
        for bound in (-HUGE, -2, -1, 0, 1, 2, 4, 5, 6, 7, HUGE):
            written = bound_at_size(bound, size)
            assert -1 <= written <= size + 1
            for count in range(size + 1):
                assert [op(count, bound) for op in compare] == [op(count, written) for op in compare]


@pytest.mark.parametrize("sentence", [
    Count("ge", Number(HUGE), X, Atom("P", [X])),
    Atom("≥", [Cardinality(X, Atom("P", [X])), Number(HUGE)]),
    Atom("<", [Number(-HUGE), Cardinality(X, Atom("P", [X]))]),
], ids=["count", "cardinality", "negative"])
def test_no_number_outside_the_solvers_integers_is_written(sentence):
    problem = FiniteDomainProblem((sentence,), 2)
    for text in (to_asp(problem), to_minizinc(problem)):
        assert str(HUGE) not in text


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_count_with_a_huge_bound_is_decided(backend):
    some, alice = Atom("P", [X]), Atom("P", [A])
    # Every small domain has at most three billion elements with P, so {0} with P = {0} refutes it.
    at_most = Count("le", Number(HUGE), X, some)
    assert backend().decide(Quantifier("∀", X, Not(some)), [at_most], max_size=2).status == "refuted"
    # No small domain has three billion elements at all, so the premise has no model there.
    at_least = Count("ge", Number(HUGE), X, some)
    verdict = backend().decide(alice, [at_least], max_size=2)
    assert (verdict.status, verdict.reason) == ("unknown", "bound_hit")


# --- the variable of a count --------------------------------------------------------------------------

def _fewer(bound_variable):
    """∀x (|{y : R(x,y)}| < |{v : Q(v)}|), with ``v`` the name of the last variable."""
    v = Variable(bound_variable)
    return Quantifier("∀", X, Atom("<", [Cardinality(Y, Atom("R", [X, Y])), Cardinality(v, Atom("Q", [v]))]))


@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("name", ["z", "x", "y"])
def test_the_name_of_a_counted_variable_does_not_matter(backend, name):
    # R empty and Q = {0} in {0, 1}: 0 < 1 for every x, and Q(1) is false.
    all_q = Quantifier("∀", X, Atom("Q", [X]))
    assert backend().decide(all_q, [_fewer(name)], max_size=2).status == "refuted"


@needs_clingo
def test_no_phantom_model_comes_out_of_a_shared_name():
    # If every x has at least as many R-successors as there are Q-elements, and two elements are Q, then
    # every x has two successors: the entailment holds, so there is no countermodel at any size.
    many = Quantifier("∀", X, Atom("≥", [Cardinality(Y, Atom("R", [X, Y])), Cardinality(X, Atom("Q", [X]))]))
    two_q = Count("ge", Number(2), X, Atom("Q", [X]))
    successors = Quantifier("∃", X, Count("ge", Number(2), Y, Atom("R", [X, Y])))
    verdict = ClingoBackend().decide(successors, [many, two_q], max_size=3)
    assert (verdict.status, verdict.reason) == ("unknown", "bound_hit")


# --- an order between individuals ---------------------------------------------------------------------

@pytest.mark.parametrize("backend", BACKENDS)
@pytest.mark.parametrize("text", [
    "∀x ¬(x < x)",                           # false in {0} with < = {(0,0)}
    "∀x ∀y (x < y ∨ y < x ∨ x = y)",         # false in {0, 1} with < empty
    "alice < bob → bob < alice",             # false in {0, 1} with < = {(0,1)}
    "∀x ∀y (x ≤ y → y ≥ x)",                 # false in {0} with ≤ = {(0,0)} and ≥ empty
    "∀x ∀y ∀z (x > y ∧ y > z → x > z)",      # false in {0, 1} with > = {(0,1), (1,0)}
])
def test_an_order_between_individuals_is_a_relation_the_countermodel_chooses(backend, text):
    assert backend().decide(parse(text), max_size=2).status == "refuted"


def test_minizincs_own_order_is_written_between_counts_only():
    order = Atom("<", [A, B])
    text = to_minizinc(FiniteDomainProblem((order,), 2))
    assert "array[DOM, DOM] of var bool: px__3c_;" in text
    assert "constraint px__3c_[k_a, k_b];" in text
    counts = Atom("<", [Cardinality(X, Atom("P", [X])), Cardinality(X, Atom("Q", [X]))])
    text = to_minizinc(FiniteDomainProblem((counts,), 2))
    assert "px__3c_" not in text and ") < sum(" in text


def test_only_an_order_between_individuals_is_declared():
    sentences = (Atom("<", [A, B]), Atom("≥", [Cardinality(X, Atom("P", [X])), Number(1)]), Atom("=", [A, B]))
    base = Signature.from_formulas(sentences)
    assert set(with_order_relations(base, sentences).predicates) == {"P", "<"}
    assert with_order_relations(base, sentences[1:]) is base


# --- sorted counts ------------------------------------------------------------------------------------

def test_a_sorted_count_is_the_count_of_the_guarded_matrix():
    human, knows = Atom("Human", [X]), Atom("Knows", [A, X])
    assert lower_msfol((SortedCount("ge", Number(501), X, "Human", knows),))[0] == Count(
        "ge", Number(501), X, And(human, knows))
    assert lower_msfol((Atom("≥", [SortedCardinality(X, "Human", knows), Number(1)]),))[0] == Atom(
        "≥", [Cardinality(X, And(human, knows)), Number(1)])
    # the membership of a sorted constant is asserted beside the count, not inside it
    member = SortedCount("le", Number(2), X, "Human", Atom("Knows", [SortedConstant("a", "Human"), X]))
    assert lower_msfol((member,))[0] == And(Atom("Human", [A]), Count("le", Number(2), X, And(human, knows)))


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_large_sorted_count_is_decided(backend):
    # Nobody knows anybody in {0} with Human = {0}, let alone 501 people.
    knows = SortedCount("ge", Number(501), Y, "Human", Atom("Knows", [X, Y]))
    assert backend().decide(SortedQuantifier("∀", X, "Human", knows), max_size=1).status == "refuted"


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_sorted_formula_outside_the_fragment_is_unsupported(backend):
    fuzzy = SortedQuantifier("∀", X, "S", WeakDisjunction(Atom("P", [X]), Not(Atom("P", [X]))))
    verdict = backend().decide(fuzzy)
    assert (verdict.status, verdict.reason) == ("unknown", "unsupported")
    assert "Łukasiewicz" in verdict.detail


@pytest.mark.parametrize("backend", BACKENDS)
def test_a_contrast_is_refuted_with_a_verified_countermodel(backend):
    # P(a) Ⓒ Q(a) says both; P empty makes it false.
    verdict = backend().decide(Contrast(Atom("P", [A]), Atom("Q", [A])), max_size=1)
    assert verdict.status == "refuted" and "not independently verified" not in (verdict.detail or "")


# --- the time limit -------------------------------------------------------------------------------------

def _chain(variables):
    """R(x0,x1) ∧ … → R(x0,x1), closed: a tautology whose grounding has size^variables instances."""
    names = [Variable(f"x{i}") for i in range(variables)]
    links = [Atom("R", [names[i], names[i + 1]]) for i in range(variables - 1)]
    body = links[0]
    for link in links[1:]:
        body = And(body, link)
    formula = Not(And(body, Not(links[0])))
    for name in reversed(names):
        formula = Quantifier("∀", name, formula)
    return formula


@needs_clingo
def test_the_limit_covers_the_grounding():
    # Twelve variables at size 4 are 4^12, about 17 million, instances of one rule: minutes of grounding.
    start = time.perf_counter()
    verdict = ClingoBackend().decide(_chain(12), timeout=700, max_size=4)
    assert (verdict.status, verdict.reason) == ("unknown", "timeout")
    assert time.perf_counter() - start < 1.9


@needs_clingo
def test_a_large_grounding_gives_the_same_answers_in_its_own_process(monkeypatch):
    monkeypatch.setattr(clingo_backend, "_INLINE_GROUNDING", 0)
    # ∀x P(x) fails in {0, 1} with P = {0}; the tautology P(a) ∨ ¬P(a) has no countermodel.
    premise = Atom("P", [A])
    refuted = ClingoBackend().decide(Quantifier("∀", X, Atom("P", [X])), [premise], timeout=20000, max_size=2)
    assert refuted.status == "refuted"
    assert refuted.countermodel["data"]["constants"].keys() == {"a"}
    assert ClingoBackend().decide(premise, [premise], timeout=20000, max_size=1).reason == "bound_hit"


def test_the_grounding_size_counts_the_variables_of_each_rule():
    # ∀x0 ∀x1 R(x0,x1) at size 3: dom, the choice over R (9), the atom's rule (9), and for each of the two
    # quantifiers one violation rule and one rule (9 + 3 and 3 + 1), the constraint, #show. and #show pred0/2.
    problem = FiniteDomainProblem((Quantifier("∀", X, Quantifier("∀", Y, Atom("R", [X, Y]))),), 3)
    encoder = clingo_backend._AspEncoder(problem)
    lines = [line for line in encoder.render().splitlines() if not line.startswith("%")]
    assert encoder.grounding_size() == 9 + 9 + 9 + 3 + 3 + 1 + (len(lines) - 6)


def test_the_two_backends_share_the_reading_of_a_problem():
    for name in ("lower_msfol", "bound_at_size", "verify_model"):
        assert getattr(clingo_backend, name) is getattr(minizinc_backend, name)
