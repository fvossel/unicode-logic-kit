"""Resolution, tableau and Fitch search: what a clause set, an open branch and a None mean."""

from functools import reduce

import pytest

from unicode_logic_kit import MSFLParser, api
from unicode_logic_kit.atp.fitch import closed_terms, verify_proof
from unicode_logic_kit.atp.fitch_search import find_fitch_proof, fitch_prove
from unicode_logic_kit.atp.resolution import prove, refute, to_clauses
from unicode_logic_kit.atp.resolution_check import (
    ResolutionDerivation, ResolutionStep, verify_resolution_proof,
)
from unicode_logic_kit.atp.tableau import (
    TableauClosure, TableauProof, TableauStep, prove_tableau, prove_tableau_detailed,
    tableau_closed, tableau_model,
)
from unicode_logic_kit.atp.tableau_check import TableauCheckError, check_tableau_proof
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Function, Iff, Implies, Measure, Not, Or, Quantifier,
    SortedQuantifier, Variable, Xor,
)

parse = MSFLParser().parse
x, y = Variable("x"), Variable("y")


def formulas(*texts):
    return [parse(t) for t in texts]


# ---------------------------------------------------------------------------
# Clause sets of several formulas
# ---------------------------------------------------------------------------

# In each case the conjunction has a model: P = {0} on {0, 1}, or R = {(0, 1), (1, 0)}.
@pytest.mark.parametrize("texts", [
    ("∃x P(x)", "¬∀x P(x)"),
    ("∃x P(x)", "∃x ¬P(x)"),
    ("∀x ∃y R(x, y)", "∃x ∃y ¬R(x, y)"),
    ("∀x ∃y R(x, y)", "∀x ∃y ¬R(x, y)"),
])
def test_the_union_of_two_clausal_forms_is_the_clausal_form_of_the_conjunction(texts):
    first, second = formulas(*texts)
    assert refute(to_clauses(first) | to_clauses(second)) is False
    assert refute(to_clauses(And(first, second))) is False


def test_the_union_still_refutes_what_is_contradictory():
    clauses = (to_clauses(parse("∀x (Human(x) → Mortal(x))"))
               | to_clauses(parse("∃x Human(x)")) | to_clauses(parse("¬∃x Mortal(x)")))
    assert refute(clauses) is True


def test_a_clausal_form_is_a_function_of_its_formula():
    f = parse("∃x P(x)")
    assert to_clauses(f) == to_clauses(f)
    # with a shared cursor the names count up, as before
    cursor = [0]
    both = to_clauses(f, cursor) | to_clauses(parse("¬∀x P(x)"), cursor)
    assert sorted(l.to_unicode_str() for c in both for l in c) == ["P('_sk0')", "¬P('_sk1')"]


# ---------------------------------------------------------------------------
# ≠ is ¬=
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("premises, goal", [
    (["alice ≠ bob"], "¬(alice = bob)"),
    (["¬(alice = bob)"], "alice ≠ bob"),
    (["alice ≠ bob"], "bob ≠ alice"),                       # symmetry of =
    ([], "∀x ¬(x ≠ x)"),                                    # reflexivity of =
    (["P(alice)", "¬P(bob)"], "alice ≠ bob"),               # Leibniz
    (["∃≤1 x P(x)", "P(alice)", "P(bob)"], "alice = bob"),  # what "at most one" says
])
def test_resolution_reads_both_spellings_of_disequality(premises, goal):
    assert prove(formulas(*premises), parse(goal))


def test_resolution_does_not_invent_a_disequality():
    assert not prove([], parse("alice ≠ bob"))
    assert not prove(formulas("P(alice)", "P(bob)"), parse("alice = bob"))


@pytest.mark.parametrize("negative", ["alice ≠ bob", "¬(alice = bob)"])
@pytest.mark.parametrize("positive", ["alice = bob", "¬(alice ≠ bob)"])
def test_the_resolution_checker_resolves_a_disequality_against_an_equation(negative, positive):
    c1, c2 = frozenset({parse(negative)}), frozenset({parse(positive)})
    steps = (ResolutionStep(1, c1, "input"), ResolutionStep(2, c2, "input"),
             ResolutionStep(3, frozenset(), "resolve", (1, 2)))
    result = verify_resolution_proof(ResolutionDerivation((c1, c2), steps))
    assert result.ok and result.refuted
    # two literals of one sign have nothing to resolve
    same = (steps[0], ResolutionStep(2, c1, "input"), steps[2])
    assert not verify_resolution_proof(ResolutionDerivation((c1,), same)).ok


def test_the_resolution_checker_drops_a_reflexive_disequality():
    clause = frozenset({parse("x ≠ x"), parse("P(x)")})
    steps = (ResolutionStep(1, clause, "input"),
             ResolutionStep(2, frozenset({parse("P(y)")}), "reflexivity", (1,),
                            eq_literal=parse("x ≠ x")))
    assert verify_resolution_proof(ResolutionDerivation((clause,), steps)).ok


@pytest.mark.parametrize("contradiction", [
    ("alice = bob", "alice ≠ bob"), ("¬(alice ≠ bob)", "alice ≠ bob"),
    ("¬(alice ≠ bob)", "¬(alice = bob)"), ("alice = bob", "¬(alice = bob)"),
])
def test_a_branch_closes_on_either_spelling(contradiction):
    first, second = formulas(*contradiction)
    assert tableau_closed([first, second]) and tableau_closed([second, first])
    goal = second.formula if isinstance(second, Not) else Not(second)
    proof = prove_tableau_detailed([first], goal)
    check_tableau_proof(proof, [first], goal)


def test_the_tableau_checker_still_wants_the_same_two_terms():
    first, second = formulas("alice = bob", "alice ≠ carol")
    forged = TableauProof((first, Not(Not(second))), (
        TableauStep(1, 0, "alpha", Not(Not(second)), (second,)),),
        (TableauClosure(1, second, 1, first, 0),))
    with pytest.raises(TableauCheckError, match="not complementary"):
        check_tableau_proof(forged, [first], Not(second))


# ---------------------------------------------------------------------------
# The term language of the resolution checker
# ---------------------------------------------------------------------------

HEIGHT = Constant("height")


def tall(t):
    return Atom("Tall", (Measure(t, HEIGHT),))


def test_the_resolution_checker_walks_a_measure_term_like_a_function():
    """{Tall(μ(x, height))} and {¬Tall(μ(alice, height))} resolve with x ↦ alice."""
    general, denied = frozenset({tall(x)}), frozenset({Not(tall(Constant("alice")))})
    steps = (ResolutionStep(1, general, "input"), ResolutionStep(2, denied, "input"),
             ResolutionStep(3, frozenset(), "resolve", (1, 2)))
    result = verify_resolution_proof(ResolutionDerivation((general, denied), steps))
    assert result.ok and result.refuted
    # a renamed copy is the same clause, an instance is not
    assert verify_resolution_proof(ResolutionDerivation(
        (general,), (ResolutionStep(1, frozenset({tall(y)}), "input"),))).ok
    assert not verify_resolution_proof(ResolutionDerivation(
        (general,), (ResolutionStep(1, frozenset({tall(Constant("alice"))}), "input"),))).ok
    # μ(e, d) is no function of the name of a function term
    other = frozenset({Not(Atom("Tall", (Function("measure", (Constant("alice"), HEIGHT)),)))})
    steps = (steps[0], ResolutionStep(2, other, "input"), steps[2])
    assert not verify_resolution_proof(ResolutionDerivation((general, other), steps)).ok


@pytest.mark.parametrize("clause, reason", [
    (frozenset({parse("|{x : P(x)}| ≥ 1")}), "Cardinality"),
    (frozenset({parse("P(alice) ∧ Q(alice)")}), "not a literal"),
])
def test_the_resolution_checker_names_what_is_no_clause(clause, reason):
    derivation = ResolutionDerivation((clause,), (ResolutionStep(1, clause, "input"),))
    result = verify_resolution_proof(derivation)
    assert not result.ok and result.error_index == 1 and reason in result.error


# ---------------------------------------------------------------------------
# The recursion limit is a bound of the search
# ---------------------------------------------------------------------------

def test_a_search_that_builds_deeper_and_deeper_terms_ends_as_not_proved():
    """P(x) → P(f^40(x)), P(alpha) ⊢ Q(alpha) is not valid (Q empty), and every round of the
    search adds 40 levels."""
    term = x
    for _ in range(40):
        term = Function("f", (term,))
    step = Quantifier("∀", x, Implies(Atom("P", (x,)), Atom("P", (term,))))
    premises, goal = [step, parse("P(alpha)")], parse("Q(alpha)")
    assert prove(premises, goal) is False
    verdict = api.prove(goal, premises, backends=["resolution"], timeout=20000)
    assert verdict.status == "unknown"


def test_a_deeply_nested_input_ends_every_search_the_same_way():
    deep = Atom("P", ())
    for _ in range(6000):
        deep = Not(deep)
    assert prove([Atom("P", ())], deep) is False
    assert fitch_prove([Atom("P", ())], deep) is False
    assert find_fitch_proof([Atom("P", ())], deep) is None


# ---------------------------------------------------------------------------
# An open branch is a model only if it is one
# ---------------------------------------------------------------------------

TOWER = "alpha"
for _ in range(10):
    TOWER = f"f({TOWER})"


@pytest.mark.parametrize("texts", [
    ("alpha = beta", "P(alpha)", "¬P(beta)"),                       # Leibniz
    ("alpha = beta", "beta = gamma0", "alpha ≠ gamma0"),            # transitivity
    ("alpha = beta", "f(alpha) ≠ f(beta)"),                         # congruence
    ("f(alpha) = alpha", "P(alpha)", "¬P(f(f(alpha)))"),            # congruence, twice
    ("¬(alpha = alpha)",), ("alpha ≠ alpha",),                      # reflexivity
    ("alpha = beta", "alpha ≠ beta"),
    ("∀x (P(x) → P(f(x)))", "P(alpha)", f"¬P({TOWER})"),            # more terms than the pool holds
    ("P(f(x))", "¬∃y P(y)"),                                        # f(x) is a witness
    ("alpha = beta ∨ alpha ≠ beta", "P(alpha)", "¬P(alpha)"),
], ids=lambda t: ", ".join(t)[:60])
def test_an_unsatisfiable_set_has_no_model(texts):
    assert tableau_model(formulas(*texts)) is None


@pytest.mark.parametrize("texts, model", [
    (("alpha = beta", "P(alpha)"), {"alpha = beta": True, "P(alpha)": True}),
    (("alpha ≠ beta", "P(alpha)", "¬P(beta)"),
     {"alpha ≠ beta": True, "P(alpha)": True, "P(beta)": False}),
    # the first alternative contradicts the identity, so the second one is the model
    (("P(alpha)", "alpha = beta", "¬P(beta) ∨ Q(beta)"),
     {"P(alpha)": True, "alpha = beta": True, "Q(beta)": True}),
    (("∀x P(x)", "alpha = beta"), {"P(alpha)": True, "P(beta)": True, "alpha = beta": True}),
])
def test_a_branch_that_respects_identity_is_returned(texts, model):
    assert tableau_model(formulas(*texts)) == model


def test_a_cardinality_is_counted_and_not_guessed():
    with pytest.raises(NotImplementedError, match="counted in a structure"):
        tableau_model(formulas("|{x : P(x)}| = 0", "P(alpha)"))


def test_none_is_not_a_claim_of_unsatisfiability():
    """Every Qi true and every Pi false is a model of the 16 formulas; the default step bound
    ends the search before the branch is reached."""
    problem = formulas(*(f"P{i} ∨ Q{i}" for i in range(1, 16)), "¬P1")
    assert tableau_model(problem) is None
    assert tableau_closed(problem) is False                         # not unsatisfiable
    # the same set with the unit first is easy
    model = tableau_model(problem[::-1])
    assert model["P1"] is False and model["Q1"] is True
    doc = " ".join(tableau_model.__doc__.split())
    assert "``None`` is NOT the claim that ``formulas`` are unsatisfiable" in doc


# ---------------------------------------------------------------------------
# One pool of instantiation terms
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, expected", [
    ("P(1)", {"1"}), ("P(x)", {"x"}), ("P(f(x))", {"x", "f(x)"}),
    ("∀x R(x, f(x, alice))", {"alice"}),                 # f(x, alice) is bound
    ("∃y R(f(y), f(x))", {"x", "f(x)"}),
    ("∃≥2 x P(x)", set()),                                          # the bound 2 is no element
])
def test_the_closed_terms_of_a_formula(text, expected):
    assert {t.to_unicode_str() for t in closed_terms(parse(text))} == expected


@pytest.mark.parametrize("premise", [
    "P(alpha)", "P(1)", "P(x)", "P(f(x))", "P(f(1))", "P(f(f(x)))", "∀z P(f(z)) ∧ Q(x)",
])
def test_existential_introduction_finds_every_closed_witness(premise):
    goal = parse("∃y P(y)")
    assert prove_tableau([parse(premise)], goal)
    assert fitch_prove([parse(premise)], goal)


def test_a_measure_term_is_a_witness_and_a_legal_instance():
    premise, goal = tall(Constant("alice")), Quantifier("∃", y, Atom("Tall", (y,)))
    assert prove_tableau([premise], goal)
    assert verify_proof(find_fitch_proof([premise], goal)).ok


def test_a_parameter_is_one_element_and_not_all_of_them():
    assert not prove_tableau(formulas("P(x)"), parse("∀y P(y)"))
    assert not fitch_prove(formulas("P(x)"), parse("P(alpha)"))


# ---------------------------------------------------------------------------
# The Fitch search has a rule for every connective in both roles
# ---------------------------------------------------------------------------

P, Q, S = (Atom(n, ()) for n in "PQS")


@pytest.mark.parametrize("premises, goal", [
    (["(P → P) → Q ∧ S"], "Q"),                 # the antecedent has to be proved first
    (["(P → P) ↔ Q"], "Q"),                     # one side of ↔ likewise
    (["Q ↔ (P → P)"], "Q"),
    (["⊤ ↔ P"], "P"),
    (["(P ↔ Q) ↔ P"], "Q"),                     # ↔ is associative: P ↔ (Q ↔ P) is Q
    (["(P ∨ ¬P) → (Q ∨ S)", "¬Q"], "S"),
    (["P ⊕ Q", "P"], "¬Q"), (["P ⊕ Q"], "Q ⊕ P"), ([], "¬(P ⊕ P)"),
    (["P ⊕ Q ⊕ S", "P", "Q"], "S"),
    (["alice ≠ bob"], "¬(alice = bob)"),
    (["∃x ((P(x) → P(x)) → Q(x) ∧ S(x))"], "∃y Q(y)"),
    (["∀x ((P(x) → P(x)) ↔ Q(x))"], "∀y Q(y)"),
    ([], "∃x (P(x) → ∀y P(y))"),                # needs two instances
])
def test_the_fitch_search_proves_what_follows(premises, goal):
    proof = find_fitch_proof(formulas(*premises), parse(goal))
    assert proof is not None and verify_proof(proof).ok


def test_many_sorted_input_is_read_through_its_guard_image():
    def every(body):
        return SortedQuantifier("∀", x, "Human", body)

    p, q = Atom("P", (x,)), Atom("Q", (x,))
    assert fitch_prove([every(And(p, q))], every(p))
    assert not fitch_prove([every(p)], every(And(p, q)))
    sorted_parse = MSFLParser(many_sorted=True).parse
    mortal = sorted_parse("∀x:Human Mortal(x)")
    assert fitch_prove([mortal], sorted_parse("Mortal(socrates:Human)"))
    assert fitch_prove([mortal], sorted_parse("∃x:Human Mortal(x)"))      # no sort is empty
    assert not fitch_prove([mortal], parse("Mortal(socrates)"))


def _truth(f, valuation):
    if isinstance(f, Atom):
        return valuation[f.predicate]
    if isinstance(f, Not):
        return not _truth(f.formula, valuation)
    a, b = _truth(f.left, valuation), _truth(f.right, valuation)
    return {And: a and b, Or: a or b, Implies: not a or b, Iff: a == b, Xor: a != b}[type(f)]


def test_the_search_decides_the_propositional_fragment():
    """Against the truth table of three letters, on formulas of every connective."""
    import itertools
    import random
    rng = random.Random(3)

    def formula(depth):
        if depth == 0:
            return rng.choice((P, Q, S))
        cls = rng.choice((Not, And, Or, Implies, Iff, Xor))
        return Not(formula(depth - 1)) if cls is Not else cls(formula(depth - 1), formula(depth - 1))

    valid = 0
    for _ in range(120):
        premises, goal = [formula(2) for _ in range(rng.randrange(3))], formula(rng.choice((1, 2)))
        rows = [dict(zip("PQS", row)) for row in itertools.product((True, False), repeat=3)]
        follows = all(_truth(goal, v) for v in rows if all(_truth(p, v) for p in premises))
        valid += follows
        assert (find_fitch_proof(premises, goal) is not None) == follows, (premises, goal)
    assert valid > 20


def test_the_goal_directed_search_still_gives_the_short_proof():
    proof = find_fitch_proof(formulas("P", "P → Q"), parse("Q"))
    assert [step.justification.rule for step in proof.steps] == ["→E"]
    proof = find_fitch_proof([reduce(And, (P, Q, S))], P)
    assert {step.justification.rule for step in proof.steps} == {"∧E"}
