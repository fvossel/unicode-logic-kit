"""simplify_for_checking keeps the meaning the caller's semantics gives, in one pass.

The verdicts are worked out by hand on small structures and compared with the kit's own
evaluators: ``semantics.model_eval`` implements the all_different convention (an ``∃`` takes an
individual that no enclosing ``∃`` holds), ``semantics.team`` the splitting ``∨``.
"""

import itertools
import random

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Count, Implies, Not, Number, Or, Quantifier, Variable,
)
from unicode_logic_kit.fol.simplify_check import is_flat, simplify_for_checking
from unicode_logic_kit.semantics.model_eval import evaluate
from unicode_logic_kit.semantics.structures import FiniteStructure
from unicode_logic_kit.semantics.tarski import Structure
from unicode_logic_kit.semantics.team import team_satisfies

parse = MSFLParser().parse
team_parse = MSFLParser(dependence=True).parse


def structure(size, c=(), d=()):
    names = [f"e{i}" for i in range(size)]
    return FiniteStructure(
        domain=tuple(names),
        extensions={("C", 1): frozenset((names[i],) for i in c),
                    ("D", 1): frozenset((names[i],) for i in d)})


# ---------------------------------------------------------------------------
# An ∃ asks for one more individual
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, simplified, least", [
    # least: the size of the smallest domain, all of it in C and D, on which the formula holds
    ("∃x ∃y (C(x) ∧ x ≠ y)", "∃x ∃y C(x)", 2),
    ("∃x ∃y C(x)", "∃x ∃y C(x)", 2),
    ("∃x ∃y C(y)", "∃x ∃y C(y)", 2),
    ("∃x ∃y ∃z (C(x) ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z)", "∃x ∃y ∃z C(x)", 3),
    ("∃x (C(x) ∧ ∃y ¬¬C(x))", "∃x (C(x) ∧ ∃y C(x))", 2),
    ("∀x ∃y ∃z (C(y) ∧ z ≠ y)", "∃y ∃z C(y)", 2),
    # no other ∃ around or inside: the domain is not empty, which is all it asks for
    ("∃x ∀y C(y)", "∀y C(y)", 1),
    ("∀x (C(x) ∧ ∃y D(x))", "∀x (C(x) ∧ D(x))", 1),
    ("(∃x C(x)) ∧ ∃y ∀z D(z)", "∃x C(x) ∧ ∀z D(z)", 1),
])
def test_a_vacuous_exists_stays_where_it_counts(text, simplified, least):
    formula = parse(text)
    result = simplify_for_checking(formula, all_different=True)
    assert result.simplified == parse(simplified)
    for size in (1, 2, 3):
        here = structure(size, range(size), range(size))
        assert evaluate(formula, here, all_different=True) is (size >= least)
        assert evaluate(result.simplified, here, all_different=True) is (size >= least)


def test_in_plain_semantics_a_vacuous_exists_goes():
    """∃x ∃y C(x) asks for one individual when x and y may be the same."""
    result = simplify_for_checking(parse("∃x ∃y C(x)"))
    assert result.simplified == parse("∃x C(x)") and result.changed


def test_the_witnesses_of_a_count_do_not_exclude_an_exists():
    """∃≥2 x ∃y C(x): y may be the x of the count, so ∃y asks for nothing."""
    x, y = Variable("x"), Variable("y")
    formula = Count("ge", Number(2), x, Quantifier("∃", y, Atom("C", [x])))
    result = simplify_for_checking(formula, all_different=True)
    assert result.simplified == Count("ge", Number(2), x, Atom("C", [x]))
    assert evaluate(formula, structure(2, [0, 1]), all_different=True) is True
    assert evaluate(result.simplified, structure(2, [0, 1]), all_different=True) is True


def random_formula(rng, depth, scope):
    if depth == 0 or rng.random() < 0.15:
        term = Variable(rng.choice(scope)) if scope else None
        if term is None:
            return Quantifier("∃", Variable("x"), Atom("C", [Variable("x")]))
        if len(scope) > 1 and rng.random() < 0.5:
            return Atom(rng.choice("=≠"), [Variable(v) for v in rng.choices(scope, k=2)])
        return Atom(rng.choice("CD"), [term])
    kind = rng.choice(["and", "and", "or", "not", "∃", "∃", "∃", "∀", "→"])
    if kind in "∃∀":
        name = rng.choice([v for v in "xyzuw" if v not in scope])
        return Quantifier(kind, Variable(name),
                          random_formula(rng, depth - 1, scope + [name]))
    if kind == "not":
        return Not(random_formula(rng, depth - 1, scope))
    cls = {"and": And, "or": Or, "→": Implies}[kind]
    left = random_formula(rng, depth - 1, scope)
    right = left if rng.random() < 0.2 else random_formula(rng, depth - 1, scope)
    return cls(left, right)


@pytest.mark.parametrize("all_different", [False, True])
def test_the_verdict_and_the_fixpoint_on_random_formulas(all_different):
    """On every structure with up to three elements out of eight the simplified formula has
    the truth value of the original, and a second call finds nothing."""
    rng = random.Random(7)
    structures = [structure(n, c, d) for n, c, d in [
        (1, [], []), (1, [0], []), (1, [0], [0]), (2, [0], [1]), (2, [0, 1], [0]),
        (2, [], [1]), (3, [0, 1], [2]), (3, [0], [])]]
    changed = 0
    for _ in range(250):
        formula = random_formula(rng, 4, [])
        result = simplify_for_checking(formula, all_different=all_different)
        changed += result.changed
        for here in structures:
            assert evaluate(formula, here, all_different=all_different) is evaluate(
                result.simplified, here, all_different=all_different), formula.to_unicode_str()
        again = simplify_for_checking(result.simplified, all_different=all_different)
        assert not again.changed and again.simplified == result.simplified
    assert changed > 100


# ---------------------------------------------------------------------------
# A chain is flat after its operands are simplified
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, expected", [
    ("P ∧ ¬¬(P ∧ Q)", "P ∧ Q"),
    ("P ∨ ¬¬(P ∨ Q)", "P ∨ Q"),
    ("P(x) ∧ ∃y (P(x) ∧ Q(x))", "P(x) ∧ Q(x)"),
    ("(P ∨ ¬¬(P ∨ Q)) ∧ (P ∨ Q)", "P ∨ Q"),
    ("P ∧ ¬¬(a = a ∧ Q)", "P ∧ Q"),
    ("P ∧ ¬¬(Q ∧ R)", "P ∧ (Q ∧ R)"),
])
def test_one_pass_reaches_the_fixpoint(text, expected):
    result = simplify_for_checking(parse(text))
    assert result.simplified == parse(expected) and result.changed
    assert not simplify_for_checking(result.simplified).changed


# ---------------------------------------------------------------------------
# The splitting ∨ of team semantics
# ---------------------------------------------------------------------------

TWO = Structure(domain=[0, 1], predicates={("P", 1): {(0,)}})
BOTH = [{"x": 0, "y": 0}, {"x": 1, "y": 1}]


@pytest.mark.parametrize("text", [
    "=(x) ∨ =(x)", "(P(x) ∧ =(x)) ∨ P(y) ∨ (P(x) ∧ =(x))", "(∃z =(x)) ∨ ∃z =(x)"])
def test_a_repeated_dependence_atom_is_two_disjuncts(text):
    """The team {x=0, x=1} splits into two constant halves, and is not constant itself."""
    formula = team_parse(text)
    simplified = simplify_for_checking(formula).simplified
    assert len([n for n in simplified.walk() if type(n).__name__ == "Dependence"]) == 2
    assert team_satisfies(TWO, BOTH, formula) == team_satisfies(TWO, BOTH, simplified)
    assert team_satisfies(TWO, BOTH, team_parse("=(x) ∨ =(x)"))
    assert not team_satisfies(TWO, BOTH, team_parse("=(x)"))


def test_what_is_flat_or_joined_by_and_still_loses_its_duplicates():
    """P(x) holds of a team iff it holds of each assignment, so two parts of a split that
    satisfy it are one part; and ∧ asks the whole team the same question twice."""
    assert simplify_for_checking(team_parse("P(x) ∨ =(y) ∨ P(x)")).simplified == team_parse(
        "P(x) ∨ =(y)")
    assert simplify_for_checking(team_parse("=(x) ∧ =(x)")).simplified == team_parse("=(x)")
    assert is_flat(parse("∀x (P(x) ∨ ¬P(x))")) and not is_flat(team_parse("∀x =(x)"))


def test_an_exists_can_signal_to_a_slashed_one():
    """∀x ∃z ∃y/{x} x = y: z copies x, and y, which must not see x, copies z. Without ∃z the
    y has to be one value for both x, which is wrong for one of them."""
    signal = team_parse("∀x ∃z ∃y/{x} x = y")
    assert team_satisfies(TWO, [{}], signal)
    assert not team_satisfies(TWO, [{}], team_parse("∀x ∃y/{x} x = y"))
    assert simplify_for_checking(signal).simplified == signal
