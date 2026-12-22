"""The structure evaluator reads a formula as a whole, and a binder starts a new binding.

* A variable of an ∃-chain that still waits for its value is not bound by an enclosing binder of
  the same name, so the candidates of the other variables are not narrowed by that value.
* What a formula is refused for (an uninterpreted symbol, an unsupported node, a free variable)
  does not depend on the order in which its parts are evaluated.
* ``Ⓒ`` is ``∧`` in the explanations as it is in the evaluation, and two binders of one name are
  two variables of the witness.
"""

from itertools import combinations, product

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import And, Atom, Contrast, Quantifier, Variable
from unicode_logic_kit.semantics.model_eval import (
    UninterpretedSymbol, UnsupportedNode, evaluate, evaluate_detailed)
from unicode_logic_kit.semantics.structures import FiniteStructure

parse = MSFLParser().parse
AB = ("a", "b")
PAIRS = list(product(AB, repeat=2))


def subsets(items):
    return [set(chosen) for size in range(len(items) + 1) for chosen in combinations(items, size)]


# ---------------------------------------------------------------------------
# A binder starts a new binding
# ---------------------------------------------------------------------------

# The inner chain binds both variables of R, so ∃x ∃y R(x, y) in any spelling says that R is not
# empty, whatever an outer x or y is.
CHAINS = ["∃x ∃y R(x, y)", "∃x ∃y R(y, x)", "∃y ∃x R(x, y)", "∃x ∃x ∃y R(x, y)",
          "∃x ∃y ∃x R(x, y)", "∃y ∃x ∃y R(y, x)"]


@pytest.mark.parametrize("chain", CHAINS)
@pytest.mark.parametrize("relation", subsets(PAIRS), ids=lambda r: str(sorted(r)))
def test_a_chain_under_a_binder_of_its_name_is_the_closed_sentence(chain, relation):
    for members in subsets(AB):
        structure = FiniteStructure(domain=AB, extensions={
            ("R", 2): relation, ("A", 1): {(d,) for d in members}})
        some = bool(relation)
        assert evaluate(parse(chain), structure) is some
        for name in ("x", "y"):
            assert evaluate(parse(f"∀{name} {chain}"), structure) is some
            assert evaluate(parse(f"∃{name} (A({name}) ∧ {chain})"), structure) is (
                some and bool(members))
            assert evaluate(parse(f"∃=1 {name} (A({name}) ∧ {chain})"), structure) is (
                some and len(members) == 1)
            # a value for a variable that is not free changes nothing
            for value in AB:
                assert evaluate(parse(chain), structure, assignment={name: value}) is some


def test_the_witness_of_a_chain_under_a_binder_of_its_name_is_found():
    structure = FiniteStructure(domain=AB, extensions={("Q", 1): {("a",)},
                                                       ("R", 2): {("a", "b")}})
    result = evaluate_detailed(parse("∃y (Q(y) ∧ ∃x ∃y R(x, y))"), structure)
    # the outer y is a; the inner pair is (a, b), whose y is the second binder of that name
    assert (result.holds, result.witness) == (True, {"y": "a", "x": "a", "y_2": "b"})


# ---------------------------------------------------------------------------
# A refusal does not depend on the order of evaluation
# ---------------------------------------------------------------------------

# P is empty, so ∃x P(x) is false and ¬∃x P(x) is true.
EMPTY_P = FiniteStructure(domain=AB, extensions={("P", 1): set(), ("Q", 1): {("a",)}})
FALSE, TRUE = "∃x P(x)", "¬∃x P(x)"


@pytest.mark.parametrize("unread, error, symbol", [
    ("∃x Typo(x)", UninterpretedSymbol, "Typo"),
    ("∃x P(x, x)", UninterpretedSymbol, "P"),               # P at another arity
    ("P(carol)", UninterpretedSymbol, "carol"),
    ("∃x P(f(x))", UninterpretedSymbol, "f"),
    ("|{x : Typo(x)}| ≥ 0", UninterpretedSymbol, "Typo"),
    ("□∃x Q(x)", UnsupportedNode, None),
    ("|{x : Q(x)}| = y", UnsupportedNode, None),
    ("Q(y)", ValueError, None),                             # y is free and has no value
])
@pytest.mark.parametrize("around", [
    f"{FALSE} ∧ ({{}})", f"({{}}) ∧ {FALSE}", f"{TRUE} ∨ ({{}})", f"({{}}) ∨ {TRUE}",
    f"{FALSE} → ({{}})", "∃x (P(x) ∧ ({}))", "∃≥1 x (P(x) ∧ ({}))", "∀x (P(x) → ({}))"])
def test_a_formula_is_refused_wherever_the_unreadable_part_stands(unread, error, symbol, around):
    formula = MSFLParser(modal=True).parse(around.format(unread))
    with pytest.raises(error) as info:
        evaluate(formula, EMPTY_P)
    if symbol is not None:
        assert info.value.symbol == symbol
    if error is ValueError:
        assert not isinstance(info.value, LookupError) and "'y' is free" in str(info.value)


def test_a_function_without_a_result_is_found_when_it_is_needed():
    # a partial table is a defect of the structure for one argument, no property of the formula
    partial = FiniteStructure(domain=AB, extensions={("f", 2): {("a", "b")}, ("P", 1): {("b",)}})
    assert evaluate(parse("∃x P(f(x))"), partial) is True       # f(a) = b is found first
    with pytest.raises(ValueError, match="TOTAL"):
        evaluate(parse("∀x P(f(x))"), partial)


# ---------------------------------------------------------------------------
# The explanations
# ---------------------------------------------------------------------------

PQ = FiniteStructure(domain=AB, extensions={("P", 1): {("a",)}, ("Q", 1): {("b",)},
                                            ("N", 1): set()})


def exists(variable, predicate):
    v = Variable(variable)
    return Quantifier("∃", v, Atom(predicate, [v]))


@pytest.mark.parametrize("connective", [And, Contrast])
def test_a_contrast_is_explained_as_the_conjunction_it_is_evaluated_as(connective):
    true = evaluate_detailed(connective(exists("x", "P"), exists("y", "Q")), PQ)
    assert (true.holds, true.witness) == (True, {"x": "a", "y": "b"})
    false = evaluate_detailed(connective(exists("x", "P"), exists("y", "N")), PQ)
    assert (false.holds, false.failing_conjunct) == (False, exists("y", "N"))


@pytest.mark.parametrize("text, witness", [
    ("∃x P(x) ∧ ∃x Q(x)", {"x": "a", "x_2": "b"}),
    ("∃x Q(x) ∧ ∃x P(x)", {"x": "b", "x_2": "a"}),
    ("∃x (P(x) ∧ ∃x Q(x))", {"x": "a", "x_2": "b"}),
    ("∃x P(x) ∧ ∃x Q(x) ∧ ∃x ¬P(x)", {"x": "a", "x_2": "b", "x_3": "b"}),
    # the first layer is read by nothing: the matrix sees the second x alone
    ("∃x ∃x Q(x)", {"x": "b"}),
])
def test_two_binders_of_one_name_are_two_variables_of_the_witness(text, witness):
    result = evaluate_detailed(parse(text), PQ)
    assert (result.holds, result.witness) == (True, witness)


def test_a_number_that_would_give_a_variable_of_the_formula_is_skipped():
    formula = And(And(exists("x", "P"), exists("x", "Q")), exists("x_2", "P"))
    assert evaluate_detailed(formula, PQ).witness == {"x": "a", "x_3": "b", "x_2": "a"}
