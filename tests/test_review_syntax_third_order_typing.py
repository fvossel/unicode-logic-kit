"""What is known about a bound predicate belongs to its binder, and the binder says what is known."""

import pytest

from unicode_logic_kit.fol import _ho_nodes
from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, MixedSlotError, PredicateTerm, SecondOrderQuantifier, analyse_signatures,
)
from unicode_logic_kit.fol._so_nodes import ConflictingArityError
from unicode_logic_kit.hol.ho_modal import to_thf_ho_modal
from unicode_logic_kit.hol.thirdorder import to_thf_to
from unicode_logic_kit.semantics.tarski import Structure
from unicode_logic_kit.semantics.thirdorder import holds_to

SO = MSFLParser(second_order=True)
TO = MSFLParser(third_order=True)
TO_MODAL = MSFLParser(third_order=True, modal=True)


def binders(formula):
    """``(name, arity)`` of every predicate quantifier, in the order of the text."""
    return [(n.predicate, n.arity) for n in formula.walk() if isinstance(n, SecondOrderQuantifier)]


# The arities are the numbers of arguments in the scope of each binder, counted by hand.
@pytest.mark.parametrize("text, expected", [
    ("∀P P(a) ∧ ∀P P(a, b)", [("P", 1), ("P", 2)]),
    ("∀P (P(a) ∧ ∃P P(a, b))", [("P", 1), ("P", 2)]),
    ("∀P ∀Q (P(a) → Q(a, b, c)) ∨ ∃Q Q", [("P", 1), ("Q", 3), ("Q", 0)]),
    ("(∀P P(a)) ∧ P(a, b)", [("P", 1)]),                      # the free P is another symbol
])
@pytest.mark.parametrize("parser", [SO, TO, TO_MODAL])
def test_two_binders_of_one_name_are_two_variables(parser, text, expected):
    formula = parser.parse(text)
    assert binders(formula) == expected
    assert parser.parse(formula.to_unicode_str()) == formula
    assert parser.parse_with_spans(text).formula == formula


def test_two_binders_of_one_name_may_hold_different_things():
    # The first Z takes a property, the second an individual.
    formula = TO.parse("(∀Z Z(G)) ∧ (∃Z Z(a))")
    assert binders(formula) == [("Z", 1), ("Z", 1)]


@pytest.mark.parametrize("parser", [SO, TO])
def test_one_binder_still_has_one_arity(parser):
    with pytest.raises(ConflictingArityError, match=r"'P' is applied at conflicting arities \(1, 2\)"):
        parser.parse("∀P (P(a) ∧ P(a, b))")


def test_one_binder_still_has_one_kind_of_slot():
    with pytest.raises(MixedSlotError, match="slot 0 of 'Z'"):
        TO.parse("∀Z (Z(G) ∧ Z(a))")


@pytest.mark.parametrize("text, arities", [
    # (λP. P(a))(Q) is Q(a): the bare Q is a predicate of one argument, no proposition.
    ("((λP. P(a))(Q)) ∧ Q(b)", {"Q": 1}),
    ("Q(b) ∧ ((λP. P(a))(Q))", {"Q": 1}),
    ("((λP. P(a, b))(Q)) ∧ Q(b, c)", {"Q": 2}),
])
def test_a_predicate_passed_to_a_lambda_term_shows_no_arity(text, arities):
    formula = TO.parse(text)
    assert {name: analyse_signatures([formula]).arity[name] for name in arities} == arities
    assert SO.parse(text) == formula


@pytest.mark.parametrize("parser", [SO, TO])
def test_a_bound_predicate_passed_to_a_lambda_term(parser):
    assert binders(parser.parse("∀Q (((λP. P(a))(Q)) → Q(b))")) == [("Q", 1)]
    # The P of the λ is a parameter, not the P that ∀P binds.
    assert binders(parser.parse("∀P (P(a, b) ∧ ((λP. P(a))(Q)))")) == [("P", 2)]


# ---------------------------------------------------------------------------
# The arity of a binder is the arity of the analysis
# ---------------------------------------------------------------------------

EVIDENCE_OUTSIDE = "(∀Phi Positive(Phi)) → (Positive(R) ∨ ∃x ∃y R(x, y))"


@pytest.mark.parametrize("parser", [TO, TO_MODAL])
def test_the_evidence_may_stand_outside_the_scope(parser):
    # R is applied to two individuals and stands in the slot of Positive, so the slot holds binary
    # relations, and Phi stands in that slot.
    formula = parser.parse(EVIDENCE_OUTSIDE)
    assert binders(formula) == [("Phi", 2)]
    assert analyse_signatures([formula]).arity == {"Positive": 1, "Phi": 2, "R": 2}


def test_the_thf_text_declares_the_variable_with_the_type_of_the_slot():
    text = " ".join(to_thf_to(TO.parse(EVIDENCE_OUTSIDE)).split())
    assert "( $i > $i > $o ) > $o" in text                  # Positive
    assert "[PHI_P: $i > $i > $o]" in text


def test_the_modal_thf_text_does_too():
    text = " ".join(to_thf_ho_modal(TO_MODAL.parse(EVIDENCE_OUTSIDE)).split())
    assert "[PHI_P: $i > $i > mu > $o]" in text


# ---------------------------------------------------------------------------
# The analysis answers by name only where the name has one typing
# ---------------------------------------------------------------------------

def test_the_analysis_answers_for_two_binders_typed_alike():
    formula = TO.parse("(∃P Pos(P)) ∧ (∀P (P(a) → P(a)))")
    result = analyse_signatures([formula])
    assert result.arity == {"Pos": 1, "P": 1}
    assert result.slots == {"Pos": (("p", 1),), "P": ("i",)}


@pytest.mark.parametrize("text, error", [
    ("(∃P Pos(P)) ∧ (∀P ∀x ∀y (P(x, y) → P(x, y)))", ConflictingArityError),
    ("(∀P P(a)) ∧ P(a, b)", ConflictingArityError),
    ("(∀Z Z(G)) ∧ (∃Z Z(a))", MixedSlotError),
])
def test_the_analysis_never_lets_one_binder_speak_for_another(text, error):
    formula = TO.parse(text)
    with pytest.raises(error, match="'[PZ]'"):
        analyse_signatures([formula])
    apart, original = _ho_nodes.rename_predicates_apart([formula])
    assert set(original.values()) <= {"P", "Z"}
    analyse_signatures(apart)                      # and it answers once the binders are renamed apart


# Pos holds of {0} only, over {0, 1}.
POS = Structure(domain=[0, 1], predicates={("Pos", 1): {(frozenset({(0,)}),)}})


@pytest.mark.parametrize("second", ["P", "R"])
def test_the_verdict_does_not_depend_on_the_name_of_a_bound_predicate(second):
    # The first conjunct is witnessed by {0}, the second is a tautology: the conjunction is true. A
    # route that types by name may refuse the spelling with P twice; it never calls it false.
    formula = TO.parse(f"(∃P Pos(P)) ∧ (∀{second} ∀x ∀y ({second}(x, y) → {second}(x, y)))")
    try:
        verdict = holds_to(formula, POS)
    except ConflictingArityError:
        assert second == "P"
    else:
        assert verdict is True


# ---------------------------------------------------------------------------
# Renaming apart
# ---------------------------------------------------------------------------

def test_a_fresh_name_is_not_in_use():
    a = Constant("a")
    formula = And(Atom("Bound1", (a,)),
                  SecondOrderQuantifier("∀", "P", 1, And(Atom("P", (a,)), Atom("Pos", (PredicateTerm("P"),)))))
    (renamed,), original = _ho_nodes.rename_predicates_apart([formula])
    assert original == {"Bound2": "P"}
    assert renamed == And(Atom("Bound1", (a,)), SecondOrderQuantifier(
        "∀", "Bound2", 1, And(Atom("Bound2", (a,)), Atom("Pos", (PredicateTerm("Bound2"),)))))


def test_an_occurrence_belongs_to_the_innermost_binder():
    formula = SO.parse("∀P (P(a) ∧ ∃P P(a, b)) ∨ P")
    (renamed,), original = _ho_nodes.rename_predicates_apart([formula])
    assert list(original.items()) == [("Bound1", "P"), ("Bound2", "P")]
    assert renamed == SO.parse("∀Bound1 (Bound1(a) ∧ ∃Bound2 Bound2(a, b)) ∨ P")
