"""An atom is a letter only where nothing fixes its truth.

* The many-valued deciders and evaluators give an atom a value of the matrix by its text. An
  identity and an atom over a cardinality term are no such letters, so every one of them refuses
  them by name; so does the graded Kripke evaluator, as the graded evaluator does.
* A matrix may be given by its name wherever a matrix is taken.
* A functional applied to names reduces its λ-term binder by binder, so the inner binder of a
  repeated name owns the variable.
"""

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import Atom, Constant, LukEquivalence, LukNegation, Variable
from unicode_logic_kit.semantics.fuzzy import evaluate
from unicode_logic_kit.semantics.fuzzy_kripke import FuzzyKripkeModel, satisfies_fuzzy_modal
from unicode_logic_kit.semantics.manyvalued import (
    entails, is_satisfiable, is_valid, kleene_value)
from unicode_logic_kit.semantics.matrix import (
    FDE_MATRIX, K3_MATRIX, LP_MATRIX, MATRICES, matrix_entails, matrix_is_satisfiable,
    matrix_is_valid, matrix_value)

parse = MSFLParser().parse
EVERYTHING = {"alice = alice": 1.0, "alice = bob": 0.0, "P(alice)": 1.0}

# Every public decider and evaluator of a truth matrix, on one formula over the domain {alice}.
ROUTES = {
    "is_valid": lambda f: is_valid(f, "LP", {"alice"}),
    "is_satisfiable": lambda f: is_satisfiable(f, "K3", {"alice"}),
    "entails, premise": lambda f: entails([f], parse("P(alice)"), "K3", {"alice"}),
    "entails, conclusion": lambda f: entails([parse("P(alice)")], f, "LP", {"alice"}),
    "kleene_value": lambda f: kleene_value(f, EVERYTHING, {"alice"}),
    "matrix_is_valid": lambda f: matrix_is_valid(f, FDE_MATRIX, ["alice"]),
    "matrix_is_satisfiable": lambda f: matrix_is_satisfiable(f, LP_MATRIX, ["alice"]),
    "matrix_entails": lambda f: matrix_entails([f], parse("P(alice)"), K3_MATRIX, ["alice"]),
    "matrix_value": lambda f: matrix_value(f, EVERYTHING, K3_MATRIX, ["alice"]),
}


@pytest.mark.parametrize("route", ROUTES)
@pytest.mark.parametrize("text", [
    "alice = alice",                    # true whatever alice denotes, so no free letter
    "alice ≠ bob",                      # the negation of alice = bob, a second letter by text
    "∀x x = x",
    "P(alice) ∨ alice = bob",           # decided by its first part under EVERYTHING
    "|{x : P(x)}| ≥ 0",                 # a set has at least no element
    "¬(|{x : P(x)}| = |{y : P(y)}|)",   # the same set twice, in two texts
])
def test_no_many_valued_route_reads_an_interpreted_atom_as_a_letter(route, text):
    with pytest.raises(NotImplementedError, match="many-valued semantics"):
        ROUTES[route](parse(text))


@pytest.mark.parametrize("route, expected", [
    ("is_valid", True), ("is_satisfiable", True), ("entails, premise", False),
    ("entails, conclusion", True), ("kleene_value", 1.0), ("matrix_is_valid", False),
    ("matrix_is_satisfiable", True), ("matrix_entails", False), ("matrix_value", 1.0)])
def test_the_same_routes_still_decide_a_formula_of_letters(route, expected):
    # P ∨ ¬P is max(p, 1 - p), at least 1/2: designated in LP, and 1 where p is 1. It does not
    # entail P (p = 0). In FDE the value N (neither) is not designated, so it is not valid.
    assert ROUTES[route](parse("P(alice) ∨ ¬P(alice)")) == expected


@pytest.mark.parametrize("name", sorted(MATRICES))
def test_the_name_of_a_matrix_stands_for_it(name):
    matrix = MATRICES[name]
    formula, letter = parse("P ∨ ¬P"), parse("P")
    top = matrix.top
    assert matrix_is_valid(formula, name) is matrix_is_valid(formula, matrix) is (name == "LP")
    assert matrix_is_satisfiable(formula, name) is True
    assert matrix_entails([letter], formula, name) is True
    assert matrix_entails([formula], letter, name) is False
    assert matrix_value(formula, {"P": top}, name) == top


@pytest.mark.parametrize("call", [
    lambda m: matrix_is_valid(parse("P"), m), lambda m: matrix_is_satisfiable(parse("P"), m),
    lambda m: matrix_entails([], parse("P"), m), lambda m: matrix_value(parse("P"), {}, m)])
def test_another_name_or_kind_of_matrix_is_refused_by_name(call):
    with pytest.raises(ValueError, match="unknown truth matrix 'G3'.*FDE.*K3.*LP"):
        call("G3")
    with pytest.raises(TypeError, match="a truth matrix is a TruthMatrix"):
        call(None)


# ---------------------------------------------------------------------------
# The graded Kripke evaluator
# ---------------------------------------------------------------------------

A, B, X = Constant("alice"), Constant("bob"), Variable("x")
SAME = Atom("=", [A, A])


@pytest.mark.parametrize("formula", [
    SAME, LukNegation(SAME), LukEquivalence(Atom("≠", [A, B]), LukNegation(Atom("=", [A, B]))),
    Atom("<", [A, B]), MSFLParser(modal=True, fuzzy=True).parse("□ alice = alice"),
    MSFLParser(modal=True, fuzzy=True).parse("∀x x = x")])
def test_the_graded_kripke_evaluator_refuses_a_comparison_as_the_graded_one_does(formula):
    # one world without a successor: □ and ∀ would never look at the atom
    model = FuzzyKripkeModel({"w"})
    with pytest.raises(TypeError, match="Comparison atom .* the graded Kripke evaluator"):
        satisfies_fuzzy_modal(formula, model, "w")


# ---------------------------------------------------------------------------
# λ-terms in argument position
# ---------------------------------------------------------------------------

DEGREES = {"G(first)": 0.2, "G(second)": 0.9, "G(third)": 0.5}


@pytest.mark.parametrize("names, body, expected", [
    # (λx. λy. G(y)) first second = G(second), and so is its alphabetic variant λx. λx. G(x)
    (("x", "y"), "y", 0.9),
    (("x", "x"), "x", 0.9),
    (("x", "y"), "x", 0.2),
    (("y", "x"), "y", 0.2),
    # three binders: the innermost x is the third
    (("x", "x", "x"), "x", 0.5),
    (("x", "y", "x"), "x", 0.5),
    (("x", "x", "y"), "x", 0.9),
    (("x", "y", "y"), "x", 0.2),
])
def test_the_innermost_binder_of_a_name_owns_it(names, body, expected):
    arguments = ("first", "second", "third")[:len(names)]
    binders = " ".join(f"λ{name}." for name in names)
    formula = MSFLParser(fuzzy=True, third_order=True).parse(f"Rel({binders} G({body}))")
    assert evaluate(formula, DEGREES,
                    functionals={"Rel": lambda relation: relation(*arguments)}) == expected
