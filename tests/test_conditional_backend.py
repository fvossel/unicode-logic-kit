"""``api.prove`` reaches the counterfactuals: the ``conditional`` backend.

``□→`` / ``◇→`` have one reading in the kit (Lewis spheres), and every member of the modal
chain refuses them by name, so ``logic="auto"`` sends a formula holding one to the
``conditional`` backend: the bounded sphere-model search of :mod:`semantics.conditional`.
It refutes with a verified countermodel and never proves (a clean search is
UNKNOWN(bound_hit)); its time is the call's ``timeout``.
"""

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.api import prove
from unicode_logic_kit.atp.protocol import PROVED, REFUTED, UNKNOWN, default_chain
from unicode_logic_kit.semantics.conditional import CounterfactualModel, cf_satisfies

mp = MSFLParser(modal=True).parse


def _model(countermodel):
    """The CounterfactualModel a REFUTED verdict carries, rebuilt from its dict."""
    assert countermodel["kind"] == "spheres"
    worlds = tuple(countermodel["worlds"])
    return CounterfactualModel(
        worlds,
        {w: frozenset(countermodel["valuation"][w]) for w in worlds},
        {w: [frozenset(s) for s in countermodel["spheres"][w]] for w in worlds},
    ), countermodel["world"]


def test_the_chain_of_the_counterfactuals_is_the_conditional_backend():
    assert default_chain("conditional") == ("conditional",)


def test_antecedent_strengthening_is_refuted_with_a_countermodel_that_falsifies_it():
    # If P were so, Q would be; it does not follow that if P and R were so, Q would be:
    # the closest P-worlds may all be Q-worlds while the closest P∧R-world is not.
    formula = mp("(P □→ Q) → ((P ∧ R) □→ Q)")
    verdict = prove(formula, timeout=10000)
    assert verdict.status == REFUTED and verdict.backend == "conditional"
    model, world = _model(verdict.countermodel)
    assert cf_satisfies(formula, model, world) is False


def test_premises_are_read_too():
    verdict = prove(mp("(P ∧ R) □→ Q"), [mp("P □→ Q")], timeout=10000)
    assert verdict.status == REFUTED
    model, world = _model(verdict.countermodel)
    assert cf_satisfies(mp("P □→ Q"), model, world) is True
    assert cf_satisfies(mp("(P ∧ R) □→ Q"), model, world) is False


def test_a_valid_formula_is_never_proved_only_not_refuted():
    verdict = prove(mp("P □→ P"), timeout=10000, max_worlds=2)
    assert verdict.status == UNKNOWN and verdict.status != PROVED
    assert "conditional:unknown/bound_hit" in verdict.detail
    assert "isabelle_decide_counterfactual" in verdict.detail


def test_centering_chooses_the_class_of_models():
    # (P ∧ Q) → (P □→ Q) is Lewis's strong centering: valid in VC, refutable in VW
    formula = mp("(P ∧ Q) → (P □→ Q)")
    assert prove(formula, timeout=10000, centering="weak").status == REFUTED
    strong = prove(formula, timeout=10000, centering="strong", max_worlds=2)
    assert strong.status == UNKNOWN and "bound_hit" in strong.detail


def test_a_search_past_its_limit_is_unknown_timeout():
    # three atoms at three worlds: measured at over a minute
    formula = mp("((P □→ Q) ∧ (P □→ R)) → (P □→ (Q ∧ R))")
    verdict = prove(formula, timeout=300, max_worlds=3)
    assert verdict.status == UNKNOWN
    assert "conditional:unknown/timeout" in verdict.detail


def test_an_option_of_another_logic_is_refused():
    with pytest.raises(ValueError):
        prove(mp("P □→ P"), timeout=1000, frame="S4")
