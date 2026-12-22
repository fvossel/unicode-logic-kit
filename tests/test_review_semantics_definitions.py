"""Definitions and the smallest structures that satisfy them.

* ``all_different`` covers every existential, sorted ones too, does not depend on the names of
  the bound variables, and reads ⊥ as false.
* Unfolding a definition respects predicate quantifiers, and a definition set that is small as
  written is checked in time however large it is unfolded.
* A structure has an individual, and a truth table has letters only.
"""

import time

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.eval.generality import minimal_model_size
from unicode_logic_kit.eval.theory_check import (
    UnfoldDepthExceeded, UnfoldSizeExceeded, check_satisfiable, check_subsumption, check_theory,
    dependency_graph, find_cycles, unfold)
from unicode_logic_kit.fol.nodes import And, Atom, Not, Or
from unicode_logic_kit.semantics.model_eval import evaluate
from unicode_logic_kit.semantics.secondorder import satisfies_so
from unicode_logic_kit.semantics.structures import FiniteStructure
from unicode_logic_kit.semantics.tarski import Structure, satisfies
from unicode_logic_kit.semantics.truthtable import is_satisfiable_tt, is_tautology, truth_table

parse = MSFLParser().parse
sorted_parse = MSFLParser(many_sorted=True).parse
second_order = MSFLParser(second_order=True).parse
third_order = MSFLParser(third_order=True).parse


def letter(name):
    return Atom(name, ())


# ---------------------------------------------------------------------------
# The smallest structure under the all_different convention
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("read, text, plain, distinct", [
    (parse, "∃x ∃y (P(x) ∧ P(y))", 1, 2),
    # a sorted existential introduces a variable like any other, across sorts too
    (sorted_parse, "∃x:A ∃y:A (P(x) ∧ P(y))", 1, 2),
    (sorted_parse, "∃x:A ∃y:B (P(x) ∧ P(y))", 1, 2),
    (sorted_parse, "∃x:A ∃y:A ∃z:A P(z)", 1, 3),
    # an individual that is P and another that is not: 2 in every spelling
    (parse, "∃x (P(x) ∧ ∃y ¬P(y))", 2, 2),
    (parse, "∃x (P(x) ∧ ∃x ¬P(x))", 2, 2),
    # two layers of one name are two variables
    (parse, "∃x ∃x P(x)", 1, 2),
    # y differs from the outer ∃x, which is a and P; the ∀ in between has no part in it
    (parse, "∃x (P(x) ∧ ∀z ∃y ¬P(y))", 2, 2),
    (parse, "∃x (P(x) ∧ ∀x ∃y ¬P(y))", 2, 2),
    # siblings may coincide
    (parse, "∃x P(x) ∧ ∃x P(x)", 1, 1),
    # ⊥ is false in every structure, ⊤ true
    (parse, "∃x (P(x) ∧ ⊥)", None, None),
    (parse, "∃x ∃y ⊥", None, None),
    (parse, "∃x ∃y ((P(x) ∨ ⊥) ∧ ⊤)", 1, 2),
])
def test_the_smallest_model(read, text, plain, distinct):
    formula = read(text)
    for all_different, size in ((False, plain), (True, distinct)):
        result = minimal_model_size(formula, max_size=3, all_different=all_different)
        assert (result.size, result.exhausted) == (size, size is None)
        if size is not None:
            assert satisfies(formula, result.model)
            assert not any(name.startswith("$") for name, _arity in result.model.predicates)


@pytest.mark.parametrize("text", [
    "∃x (P(x) ∧ ∃x ¬P(x))", "∃x (P(x) ∧ ∀x ∃y ¬P(y))", "∃x ∃x P(x)", "∃x ∃y (P(x) ∨ ⊥)"])
def test_the_smallest_model_agrees_with_the_model_checker(text):
    # by trying every extension of P over one, two and three individuals
    formula = parse(text)
    names = ("a", "b", "c")

    def holds_somewhere(size):
        return any(evaluate(formula, FiniteStructure(names[:size], {
            ("P", 1): {(names[i],) for i in range(size) if bits >> i & 1}}), all_different=True)
            for bits in range(2 ** size))

    smallest = next(size for size in (1, 2, 3) if holds_somewhere(size))
    assert minimal_model_size(formula, max_size=3, all_different=True).size == smallest


# ---------------------------------------------------------------------------
# Predicate quantifiers in definitions
# ---------------------------------------------------------------------------

def test_a_bound_predicate_is_no_use_of_a_definition():
    definitions = {"Aa": parse("Raw ∧ ¬Raw"), "Bb": second_order("∃Aa Aa"),
                   "Cc": second_order("(∃Aa Aa) ∧ Aa")}
    assert dependency_graph(definitions) == {"Aa": frozenset(), "Bb": frozenset(),
                                             "Cc": frozenset({"Aa"})}
    assert unfold("Bb", definitions) == definitions["Bb"]
    # the free Aa is replaced, the bound one next to it is not
    assert unfold("Cc", definitions) == second_order("(∃Aa Aa) ∧ (Raw ∧ ¬Raw)")
    assert find_cycles({"Aa": second_order("∃Aa Aa")}) == ()


@pytest.mark.parametrize("read, body, unfolded", [
    (second_order, "∃P (P ∧ Cc)", "∃P1 (P1 ∧ P)"),
    (second_order, "∀P (P → Cc)", "∀P1 (P1 → P)"),
    # P1 is taken, by a quantifier or by a free predicate
    (second_order, "∃P (P ∧ ∃P1 (P1 ∧ Cc))", "∃P2 (P2 ∧ ∃P1 (P1 ∧ P))"),
    (second_order, "∃P (P ∧ (P1 ∧ Cc))", "∃P2 (P2 ∧ (P1 ∧ P))"),
    # the bound predicate is renamed where it is an argument, too
    (third_order, "∃P (Pos(P) ∧ (P(alice) ∧ Cc))", "∃P1 (Pos(P1) ∧ (P1(alice) ∧ P))"),
    # nothing to capture: nothing renamed
    (second_order, "(∃P P) ∧ Cc", "(∃P P) ∧ P"),
    (second_order, "∃Q (Q ∧ Cc)", "∃Q (Q ∧ P)"),
])
def test_a_predicate_quantifier_captures_nothing(read, body, unfolded):
    definitions = {"Cc": parse("P"), "Dd": read(body)}
    assert unfold("Dd", definitions) == read(unfolded)


@pytest.mark.parametrize("p", [False, True])
def test_the_unfolded_definition_has_the_truth_value_of_the_definition(p):
    # ∃P (P ∧ C) with C defined as the free P is true exactly where the free P is
    unfolded = unfold("Dd", {"Cc": parse("P"), "Dd": second_order("∃P (P ∧ Cc)")})
    assert satisfies_so(unfolded, Structure((0,), predicates={("P", 0): p})) is p


# ---------------------------------------------------------------------------
# Small definitions with a large expansion
# ---------------------------------------------------------------------------

def ladder(height, base):
    """D_i := (D_{i-1} ∧ P_i) ∨ (D_{i-1} ∧ ¬P_i), so every D_i says what D0 says."""
    definitions = {"D0": base}
    for i in range(1, height + 1):
        below, p = letter(f"D{i - 1}"), letter(f"P{i}")
        definitions[f"D{i}"] = Or(And(below, p), And(below, Not(p)))
    return definitions


@pytest.mark.parametrize("height", [3, 40])
def test_a_ladder_of_definitions_is_decided_within_the_budget(height):
    # at height 40 the unfolded formula has more than 2**40 nodes
    definitions = {**ladder(height, letter("P0")), "Base": letter("P0"), "Other": letter("Q")}
    top = f"D{height}"
    start = time.perf_counter()
    result = check_satisfiable(top, definitions, timeout=2000)
    assert result.status == "satisfiable" and result.witness is not None
    assert (result.unfolded is None) is (height == 40)
    assert check_subsumption(top, "Base", definitions, timeout=2000).status == "entailed"
    assert check_subsumption("Base", top, definitions, timeout=2000).status == "entailed"
    refuted = check_subsumption(top, "Other", definitions, timeout=2000)
    assert refuted.status == "refuted" and refuted.countermodel is not None
    dead = ladder(height, And(letter("P0"), Not(letter("P0"))))
    assert check_satisfiable(top, dead, timeout=2000).status == "unsatisfiable"
    assert time.perf_counter() - start < 10.0


def test_the_size_is_counted_and_a_larger_formula_is_refused():
    definitions = ladder(4, letter("P0"))
    unfolded = unfold("D4", definitions)
    size = sum(1 for _ in unfolded.walk())
    # n(0) = 1 and n(i) = 2 n(i-1) + 6: the two copies, ∨, two ∧, ¬ and two P_i
    assert size == 106
    assert unfold("D4", definitions, max_nodes=106) == unfolded
    with pytest.raises(UnfoldSizeExceeded, match="106 nodes, above max_nodes=105"):
        unfold("D4", definitions, max_nodes=105)
    with pytest.raises(UnfoldDepthExceeded, match="over 10"):
        unfold("D200", ladder(200, letter("P0")), max_depth=200)


def test_a_cycle_below_a_ladder_is_still_a_cycle():
    definitions = {**ladder(40, letter("Loop")), "Loop": And(letter("Loop"), letter("P0"))}
    assert check_satisfiable("D40", definitions).status == "cyclic"
    assert find_cycles(definitions) == (("Loop", "Loop"),)


def test_the_cycles_of_a_graph_with_many_paths_are_found_at_once():
    # two definitions on each of 40 levels, both used by both of the next: 2**40 paths, no cycle
    definitions = {"A0": letter("P"), "B0": letter("Q")}
    for i in range(1, 41):
        both = And(letter(f"A{i - 1}"), letter(f"B{i - 1}"))
        definitions.update({f"A{i}": both, f"B{i}": both})
    start = time.perf_counter()
    assert find_cycles(definitions) == ()
    definitions["A0"] = letter("A1")
    # A0 uses A1, which uses A0 and B0
    assert find_cycles(definitions) == (("A0", "A1", "A0"),)
    assert check_theory({"A": letter("P")}).cycles == ()
    assert time.perf_counter() - start < 5.0


def test_every_elementary_cycle_of_a_component_is_returned_once():
    everyone = And(And(letter("A"), letter("B")), letter("C"))
    assert find_cycles({"A": everyone, "B": everyone, "C": everyone}) == (
        ("A", "A"), ("A", "B", "A"), ("A", "B", "C", "A"), ("A", "C", "A"), ("A", "C", "B", "A"),
        ("B", "B"), ("B", "C", "B"), ("C", "C"))


# ---------------------------------------------------------------------------
# A structure and a table
# ---------------------------------------------------------------------------

def test_a_structure_without_an_individual_is_refused():
    # over no individual ∀x P(x) and ∀x ¬P(x) would both hold
    with pytest.raises(ValueError, match="the domain is empty"):
        FiniteStructure(domain=())


@pytest.mark.parametrize("text", ["|{x : P(x)}| ≥ 0", "Q ∨ |{x : P(x)}| = |{y : P(y)}|",
                                  "∃≥1 x P(x)", "Q → ∃=2 x P(x)"])
@pytest.mark.parametrize("ask", [truth_table, is_tautology, is_satisfiable_tt])
def test_a_formula_that_counts_has_no_truth_table(ask, text):
    with pytest.raises(ValueError, match="no finite truth table|cardinality is not interpreted"):
        ask(parse(text))


@pytest.mark.parametrize("text", [
    "a = a",                    # true of every individual, and a letter would be false in a row
    "a = b ∧ a ≠ b",            # false of every two, and two letters would both be true in a row
    "P → a ≠ b", "¬(P ∧ a = b)"])
@pytest.mark.parametrize("ask", [truth_table, is_tautology, is_satisfiable_tt])
def test_an_identity_is_no_letter_of_a_truth_table(ask, text):
    with pytest.raises(ValueError, match="refused by name"):
        ask(parse(text))


def test_a_quantified_identity_is_refused_as_quantified():
    with pytest.raises(ValueError, match="no finite truth table"):
        truth_table(parse("∀x x = x"))
