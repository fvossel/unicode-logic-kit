"""Minimal models: every size searched, sorts read as predicates, and a predicate is name plus arity.

The expected values are derived by hand in the comments.
"""

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import SecondOrderQuantifier
from unicode_logic_kit.semantics.nonmonotonic import (
    circumscription_entails_so, circumscription_formula, minimal_entails, minimal_models)
from unicode_logic_kit.semantics.secondorder import (
    CandidateBoundExceeded, holds, so_is_valid_finite)
from unicode_logic_kit.semantics.tarski import Structure

_UNSORTED, _SORTED = MSFLParser(), MSFLParser(many_sorted=True)


def p(text):
    """The formula of ``text``: many-sorted where it writes a sort, unsorted where it does not."""
    return (_SORTED if ":" in text else _UNSORTED).parse(text)


# ---------------------------------------------------------------------------
# A size that is not searched gives no answer.
# ---------------------------------------------------------------------------

THREE = ["alice ≠ bob", "bob ≠ carol", "alice ≠ carol", "Likes(alice, bob)", "Knows(bob, carol)"]


@pytest.mark.parametrize("conclusion", ["Likes(alice, bob)", "¬Likes(alice, bob)"])
def test_a_size_above_the_candidate_bound_is_refused_and_not_skipped(conclusion):
    # The premises need three elements. Size 3 has 2 ** 18 tables for each of the 5 ways to name
    # three constants up to renaming, which is above the bound of 2 ** 20.
    with pytest.raises(CandidateBoundExceeded, match="minimal_entails: domain size 3") as caught:
        minimal_entails([p(t) for t in THREE], p(conclusion))
    assert (caught.value.size, caught.value.candidates) == (3, 5 * 2 ** 18)
    with pytest.raises(CandidateBoundExceeded, match="minimal_models: domain size 3"):
        minimal_models([p(t) for t in THREE])


def test_the_way_out_the_refusal_names_gives_the_answer():
    premises = [p(t) for t in THREE[:4]]
    # One binary relation over three elements: 5 · 2 ** 9 = 2560 candidates.
    with pytest.raises(CandidateBoundExceeded, match="raise max_candidates to at least 2560"):
        minimal_entails(premises, p("Likes(alice, bob)"), max_size=3, max_candidates=2559)
    # In a minimal model Likes holds of the one pair it must hold of.
    assert minimal_entails(premises, p("Likes(alice, bob) ∧ ¬Likes(bob, alice)"), max_size=3,
                           max_candidates=2560) is True


def test_a_refutation_at_a_smaller_size_is_an_answer():
    # At size 1 the least relation is empty, so ∃ fails there, whatever the larger sizes hold.
    assert minimal_entails([p("∀x ∀y ∀z (T(x, y, z) → T(y, x, z))")], p("∃x T(x, x, x)")) is False


def test_premises_without_a_model_in_the_searched_sizes_entail_everything():
    assert minimal_models([p("P(alice)"), p("¬P(alice)")], max_size=2) == []
    assert minimal_entails([p("P(alice)"), p("¬P(alice)")], p("Q(alice)"), max_size=2) is True


# ---------------------------------------------------------------------------
# A sort is the unary predicate of its name.
# ---------------------------------------------------------------------------

def extensions(models, *names):
    return sorted(tuple(tuple(sorted(d for (d,) in m.extension(name, 1))) for name in names)
                  for m in models)


def test_minimal_models_of_many_sorted_premises():
    found = minimal_models([p("∀x:Human Mortal(x)")], max_size=2)
    assert all(m.sorts for m in found)
    # A sort is not empty: the least Human has one element, and Mortal is exactly that one.
    # One such model over {0}, two over {0, 1}.
    assert extensions(found, "Human", "Mortal") == [((0,), (0,)), ((0,), (0,)), ((1,), (1,))]
    assert minimal_entails([p("∀x:Human Mortal(x)")], p("Mortal(socrates:Human)"), max_size=2)
    # Two humans are not entailed to be different, and are entailed to be one: Human is minimised.
    assert minimal_entails([p("∀x:Human Mortal(x)")], p("∀x:Human ∀y:Human x = y"), max_size=2)


def test_only_the_named_predicates_are_minimised_among_sorts_and_predicates():
    found = minimal_models([p("∀x:Human Mortal(x)")], circumscribed={"Mortal"}, max_size=2)
    # Human is fixed: for each non-empty Human the least Mortal is Human itself.
    assert extensions(found, "Human", "Mortal") == [
        ((0,), (0,)), ((0,), (0,)), ((0, 1), (0, 1)), ((1,), (1,))]


HUMAN = Structure((0, 1), constants={"alice": 0},
                  predicates={("Human", 1): {(0,), (1,)}, ("Mortal", 1): {(1,)}},
                  sorts={"Human": (0, 1)})


@pytest.mark.parametrize("premise", ["∃x:Human Mortal(x)", "∃x (Human(x) ∧ Mortal(x))"])
def test_a_circumscribed_sort_is_replaced_in_the_second_copy_too(premise):
    # Human must hold of alice (0) and of some mortal, and 1 is the only mortal: {0, 1} is least.
    axiom = circumscription_formula([p(premise), p("Human(alice)")], ["Human"])
    assert holds(axiom, HUMAN) is True
    # With 0 mortal as well, {0} would do.
    wasteful = Structure((0, 1), constants={"alice": 0}, sorts={"Human": (0, 1)},
                         predicates={("Mortal", 1): {(0,), (1,)}})
    assert holds(axiom, wasteful) is False


@pytest.mark.parametrize("premises, conclusion, expected", [
    ([], "∀x:Human ∀y:Human x = y", True),              # a least non-empty set has one element
    ([], "∃x:Human ∃y:Human x ≠ y", False),
    (["Human(alice)"], "∀x:Human x = alice:Human", True),
    (["∃x:Human Mortal(x)"], "∀x:Human Mortal(x)", True),
    (["Mortal(alice:Human)"], "∀x:Human Mortal(x)", True),
    (["Mortal(alice:Human)", "Human(bob)"], "∀x:Human Mortal(x)", False),   # bob need not be
])
def test_the_axiom_and_the_minimal_models_agree_on_a_circumscribed_sort(premises, conclusion, expected):
    premises, conclusion = [p(t) for t in premises], p(conclusion)
    assert minimal_entails(premises, conclusion, {"Human"}, max_size=2) is expected
    axiom = circumscription_entails_so(premises, ["Human"], conclusion)
    assert so_is_valid_finite(axiom, max_size=2) is expected


# ---------------------------------------------------------------------------
# A predicate is its name together with its arity.
# ---------------------------------------------------------------------------

def bound(formula):
    return [(n.predicate, n.arity) for n in formula.walk() if isinstance(n, SecondOrderQuantifier)]


TWO_ARITIES = ["P(alice)", "P(alice, bob)"]


def test_the_axiom_replaces_the_circumscribed_arity_and_leaves_the_other():
    axiom = circumscription_formula([p(t) for t in TWO_ARITIES], [("P", 1)])
    least = {("P", 1): {(0,)}, ("P", 2): {(0, 1)}}
    names = {"alice": 0, "bob": 1}
    assert holds(axiom, Structure((0, 1), constants=names, predicates=least)) is True
    # P/1 = {0, 1} satisfies the premises and is not least; P/2 is fixed, so its size is free.
    larger = {("P", 1): {(0,), (1,)}, ("P", 2): {(0, 1)}}
    assert holds(axiom, Structure((0, 1), constants=names, predicates=larger)) is False
    fixed = {("P", 1): {(0,)}, ("P", 2): {(0, 1), (1, 1)}}
    assert holds(axiom, Structure((0, 1), constants=names, predicates=fixed)) is True


def test_both_arities_can_be_circumscribed_together():
    axiom = circumscription_formula([p(t) for t in TWO_ARITIES], [("P", 1), ("P", 2)])
    names = [name for name, _ in bound(axiom)]
    assert len(set(names)) == 2 and sorted(arity for _, arity in bound(axiom)) == [1, 2]
    s = Structure((0, 1), constants={"alice": 0, "bob": 1},
                  predicates={("P", 1): {(0,)}, ("P", 2): {(0, 1), (1, 1)}})
    assert holds(axiom, s) is False
    s.predicates[("P", 2)] = {(0, 1)}
    assert holds(axiom, s) is True


@pytest.mark.parametrize("spec, expected", [([("P", 1)], True), ([("P", 2)], False)])
def test_the_pair_selects_the_same_predicate_in_both_routes(spec, expected):
    premises, conclusion = [p(t) for t in TWO_ARITIES], p("∀x (P(x) → x = alice)")
    assert minimal_entails(premises, conclusion, set(spec), max_size=2) is expected
    assert so_is_valid_finite(circumscription_entails_so(premises, spec, conclusion),
                              max_size=2) is expected


@pytest.mark.parametrize("premises, circumscribed", [
    (["P(alice)"], ["P"]),
    (["∀x (Bird(x) ∧ ¬Ab(x) → Flies(x))", "Bird(tweety)"], ["Ab"]),
    (["R(alice, bob)", "Q"], ["R", "Q"]),               # two places, and none
    (["∀x0 R(x0, alice)"], ["R"]),                      # a premise that binds x0 itself
])
def test_the_text_of_the_axiom_reads_back_as_the_axiom(premises, circumscribed):
    # a variable is one letter and digits, so every name the axiom makes up has that form
    axiom = circumscription_formula([p(t) for t in premises], circumscribed)
    assert MSFLParser(second_order=True).parse(axiom.to_unicode_str()) == axiom


def test_a_bare_name_at_two_arities_is_still_ambiguous_for_the_axiom():
    with pytest.raises(ValueError, match="conflicting arities"):
        circumscription_formula([p(t) for t in TWO_ARITIES], ["P"])
