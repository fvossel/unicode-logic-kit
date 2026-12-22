"""The universe of a probabilistic program, identity in it, and the limits of the two routes.

Every expected probability is derived by hand in the comment next to it.
"""

import time
from fractions import Fraction as F

import pytest

from unicode_logic_kit import MSFLParser, SearchTimeout
from unicode_logic_kit.fol.nodes import (
    And, Atom, Cardinality, Constant, Function, Implies, Not, Number, Or, Quantifier, Variable)
from unicode_logic_kit.prob import ProbConstraint, ProbFact, ProbProgram, entailment_bounds, query

parse = MSFLParser().parse
METHODS = ["enumerate", "compile"]
methods = pytest.mark.parametrize("method", METHODS)

x, y, z = Variable("x"), Variable("y"), Variable("z")


def forall(*variables_and_body):
    *variables, body = variables_and_body
    for variable in reversed(variables):
        body = Quantifier("∀", variable, body)
    return body


def exists(variable, body):
    return Quantifier("∃", variable, body)


def atom(name, *args):
    return Atom(name, args)


def edges(*triples):
    return [ProbFact(atom("Edge", a, b), F(p)) for a, b, p in triples]


PATHS = [forall(x, y, Implies(atom("Edge", x, y), atom("Path", x, y))),
         forall(x, y, z, Implies(And(atom("Edge", x, y), atom("Path", y, z)), atom("Path", x, z)))]

NODES = {
    "constants": (Constant("one"), Constant("two"), Constant("three")),
    "numerals": (Number(1), Number(2), Number(3)),
    "decimals": (Number(0.5), Number(1.5), Number(2.5)),
    "both": (Number(1), Constant("two"), Number(3)),
}


@methods
@pytest.mark.parametrize("kind", list(NODES))
def test_a_rule_is_grounded_over_every_individual_of_the_program(kind, method):
    a, b, c = NODES[kind]
    program = ProbProgram(edges((a, b, "1/2"), (b, c, "1/3")), PATHS)
    # Path(a, b) needs the one edge: 1/2. Path(a, c) needs both, independent: 1/2 · 1/3 = 1/6.
    assert query(program, atom("Path", a, b), method=method) == F(1, 2)
    assert query(program, atom("Path", a, c), method=method) == F(1, 6)
    # ∃z Path(a, z) holds iff the first edge is there; ∀z Path(a, z) never does: no path to a.
    assert query(program, exists(z, atom("Path", a, z)), method=method) == F(1, 2)
    assert query(program, forall(z, atom("Path", a, z)), method=method) == 0


@methods
def test_a_quantified_goal_ranges_over_constants_and_numerals(method):
    program = ProbProgram([ProbFact(atom("Heads", Number(1)), F(1, 2)),
                           ProbFact(atom("Heads", Constant("alice")), F(1, 2))], [])
    # 1 − 1/2 · 1/2 = 3/4 for "some", 1/2 · 1/2 = 1/4 for "all".
    assert query(program, exists(x, atom("Heads", x)), method=method) == F(3, 4)
    assert query(program, forall(x, atom("Heads", x)), method=method) == F(1, 4)


@methods
def test_a_quantifier_that_binds_nothing_needs_no_individual(method):
    rain, wet = atom("Rain"), atom("Wet")
    program = ProbProgram([ProbFact(rain, F(1, 2))], [forall(x, Implies(rain, wet))])
    assert query(program, wet, method=method) == F(1, 2)
    assert query(program, exists(x, wet), method=method) == F(1, 2)
    assert query(program, forall(x, Not(wet)), method=method) == F(1, 2)


FOREIGN_TERMS = {
    "function": Function("f", (Constant("alice"),)),
    "function of a variable": Function("f", (x,)),
    "arithmetic": Function("+", (Number(1), Number(2))),
    "cardinality": Cardinality(y, atom("P", y)),
}


@pytest.mark.parametrize("term", list(FOREIGN_TERMS.values()), ids=list(FOREIGN_TERMS))
def test_a_term_outside_the_universe_is_refused_where_it_is_read(term):
    foreign = atom("P", term)
    rain = [ProbFact(atom("Rain"), F(1, 2))]
    with pytest.raises(ValueError, match="variables, constants and numerals only"):
        ProbFact(foreign, F(1, 2))
    with pytest.raises(ValueError, match="variables, constants and numerals only"):
        ProbProgram(rain, [forall(x, Implies(foreign, atom("Q")))])
    with pytest.raises(ValueError, match="variables, constants and numerals only"):
        ProbProgram(rain, [forall(x, Implies(atom("Q"), foreign))])
    with pytest.raises(ValueError, match="variables, constants and numerals only"):
        query(ProbProgram(rain, []), foreign)


@methods
@pytest.mark.parametrize("goal, names", [
    (atom("Rain", x), "x"),
    (Not(atom("Rain", x)), "x"),
    (And(atom("Rain", Constant("alice")), Not(atom("Rain", x))), "x"),
    (Or(exists(x, atom("Rain", x)), atom("Rain", y)), "y"),
    (Atom("=", (x, x)), "x"),
], ids=str)
def test_a_goal_with_a_free_variable_is_refused(goal, names, method):
    program = ProbProgram([ProbFact(atom("Rain", Constant("alice")), F(1, 2))], [])
    with pytest.raises(ValueError, match=rf"free variable\(s\) \['{names}'\]"):
        query(program, goal, method=method)


# ---------------------------------------------------------------------------
# Identity over the universe: two individuals are one iff they are the same term.
# ---------------------------------------------------------------------------

@methods
@pytest.mark.parametrize("goal, value", [
    ("alice = alice", 1), ("alice ≠ alice", 0), ("alice = bob", 0), ("alice ≠ bob", 1),
    ("¬(alice = bob)", 1), ("1 = 1", 1), ("1 = 2", 0), ("1 ≠ alice", 1),
    ("∀x x = x", 1),
    ("∃x (Likes(alice, x) ∧ x ≠ alice)", F(1, 2)),     # Likes(alice, bob) alone
    ("∃x (Likes(alice, x) ∧ x = alice)", F(1, 3)),     # Likes(alice, alice) alone
])
def test_a_ground_identity_is_decided(goal, value, method):
    program = ProbProgram([ProbFact(parse("Likes(alice, bob)"), F(1, 2)),
                           ProbFact(parse("Likes(alice, alice)"), F(1, 3))], [])
    assert query(program, parse(goal), method=method) == value


@methods
def test_an_identity_in_a_rule_body_selects_the_instances(method):
    parent = lambda a, b: parse(f"Parent({a}, {b})")
    program = ProbProgram(
        [ProbFact(parent("carol", "alice"), F(1, 2))],
        [parse("∀x ∀y ∀z ((Parent(z, x) ∧ Parent(z, y) ∧ x ≠ y) → Sibling(x, y))"),
         parse("∀x ∀y ((Parent(x, y) ∧ x = x) → Older(x, y))"),
         parse("∀x ∀y ((Parent(x, y) ∧ x = y) → Odd(x))")],
        [parent("carol", "bob")])
    # Carol is Bob's parent for certain and Alice's with 1/2, so the two are siblings with 1/2.
    assert query(program, parse("Sibling(alice, bob)"), method=method) == F(1, 2)
    # Nobody is a sibling of themselves: x ≠ x is false in every instance.
    assert query(program, parse("Sibling(bob, bob)"), method=method) == 0
    assert query(program, parse("Older(carol, alice)"), method=method) == F(1, 2)
    assert query(program, parse("∃x Odd(x)"), method=method) == 0


@pytest.mark.parametrize("identity", ["alice = bob", "alice ≠ bob", "alice = alice"])
def test_an_identity_is_no_atom_a_program_can_derive(identity):
    rain = ProbFact(atom("Rain"), F(1, 2))
    with pytest.raises(ValueError, match="identity atom"):
        ProbFact(parse(identity), F(1, 2))
    with pytest.raises(ValueError, match="identity atom"):
        ProbProgram([rain], [Implies(atom("Rain"), parse(identity))])
    with pytest.raises(ValueError, match="identity atom"):
        ProbProgram([rain], [], [parse(identity)])


# ---------------------------------------------------------------------------
# The bounds: a possible world is a truth assignment and interprets no term.
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("strategy", ["direct", "column_generation"])
@pytest.mark.parametrize("formula", [
    parse("alice = alice"), parse("Rain ∧ alice ≠ bob"),
    parse("|{x : P(x)}| ≥ 0"), parse("|{x : P(x)}| = 1")], ids=str)
def test_the_bounds_refuse_an_atom_that_is_no_letter(formula, strategy):
    rain = ProbConstraint.exact(atom("Rain"), F(1, 3))
    with pytest.raises(ValueError, match="refused by name"):
        entailment_bounds([rain], formula, strategy=strategy)
    with pytest.raises(ValueError, match="refused by name"):
        entailment_bounds([ProbConstraint.exact(formula, F(1, 3))], atom("Rain"), strategy=strategy)
    with pytest.raises(ValueError, match="refused by name"):
        entailment_bounds([ProbConstraint.exact(atom("Rain"), F(1, 3), formula)], atom("Rain"),
                          strategy=strategy)


def test_the_time_limit_of_the_bounds_reaches_the_optimiser():
    # Twelve atoms are 4096 variables: Z3's optimiser runs for many seconds on this program, in
    # one call into C that nothing in Python can end. The limit is Z3's own.
    letters = [atom(f"A{i}") for i in range(12)]
    constraints = [ProbConstraint(Or(a, Not(b)), F(1, 3), F(2, 3))
                   for a, b in zip(letters, letters[1:])]
    goal = letters[0]
    for letter in letters[1:]:
        goal = And(goal, letter)
    start = time.perf_counter()
    with pytest.raises(SearchTimeout):
        entailment_bounds(constraints, goal, timeout=700)
    assert time.perf_counter() - start < 5
