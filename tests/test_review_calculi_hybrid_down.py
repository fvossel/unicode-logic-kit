"""``down_decide`` puts one question to both of its routes and goes on when one of them cannot take it."""

import pytest

from unicode_logic_kit.atp import hybrid_down
from unicode_logic_kit.atp.hybrid_down import down_decide
from unicode_logic_kit.fol._hybrid_nodes import Down
from unicode_logic_kit.fol.nodes import (
    Announce, Atom, Box, CommonKnowledge, Constant, Implies, Knows, Nominal, Not, Obligatory,
    Permitted, Quantifier, Since, Until, Variable,
)

P, Q, A = Atom("P", ()), Atom("Q", ()), Constant("a")
D_AXIOM = Implies(Obligatory(P), Permitted(P))
FACTIVE = Implies(Knows(A, P), P)


@pytest.mark.parametrize("formula, options, status", [
    # Oφ → Pφ says that the relation is serial. A world without a successor refutes it on K.
    (D_AXIOM, {}, "proved"),
    (D_AXIOM, {"systems": {"deontic": "KD"}}, "proved"),
    (D_AXIOM, {"systems": {"deontic": "K"}}, "refuted"),
    (D_AXIOM, {"systems": {"deontic": "K4"}}, "refuted"),
    # K_a P → P says that the relation is reflexive
    (FACTIVE, {}, "refuted"),
    (FACTIVE, {"systems": {"epistemic": "S5"}}, "proved"),
    (FACTIVE, {"systems": {"epistemic": "T"}}, "proved"),
    (FACTIVE, {"systems": {"epistemic": "K4"}}, "refuted"),
    # a deontic system for a formula without a deontic operator changes nothing
    (FACTIVE, {"systems": {"epistemic": "S5", "deontic": "KD"}}, "proved"),
    # GL has no first-order frame condition, so only the search can take it; □P → P fails at a world
    # without a successor, which is a GL frame
    (Implies(Box(P), P), {"frame": "GL"}, "refuted"),
], ids=str)
def test_both_routes_get_the_systems_of_the_question(formula, options, status):
    assert down_decide(formula, max_worlds=2, **options).status == status


@pytest.mark.parametrize("formula", [
    # each fails in one or two worlds: a U / S with Q now and never again, C P without Q, …
    Down(Nominal("i"), Implies(Until(P, Q), Not(Q))),
    Implies(Since(P, Q), Not(Q)),
    Implies(CommonKnowledge((A,), P), Q),
    Announce(P, Q),
], ids=lambda f: f.to_unicode_str())
def test_a_formula_one_route_does_not_translate_is_refuted_by_the_other(formula):
    verdict = down_decide(formula, max_worlds=2)
    assert verdict.status == "refuted" and verdict.countermodel["kind"] == "kripke"
    assert "down_is_valid: unsupported" in verdict.detail


def test_a_formula_neither_route_takes_is_an_unknown_that_names_both_refusals():
    x = Variable("x")
    verdict = down_decide(Quantifier("∀", x, Atom("P", (x,))), max_worlds=1)
    assert (verdict.status, verdict.reason) == ("unknown", "unsupported")
    assert "down_is_valid: " in verdict.detail and "kripke-enum: unsupported" in verdict.detail


def test_a_family_only_the_translation_knows_does_not_stop_it():
    # the search has no "assertive" family; the translation proves the instance of excluded middle
    from unicode_logic_kit.fol.nodes import Or
    assert down_decide(Or(P, Not(P)), systems={"assertive": "KD45"}).status == "proved"
    verdict = down_decide(P, systems={"assertive": "KD45"})
    assert verdict.status == "unknown" and "kripke-enum: unsupported" in verdict.detail


@pytest.mark.parametrize("options", [{"frame": "no such system"}, {"systems": {"epistemic": "no such system"}},
                                     {"systems": {"no such family": "K"}}, {"systems": {"deontic": "nonsense"}}],
                         ids=str)
def test_a_name_neither_route_knows_still_raises(options):
    with pytest.raises(ValueError):
        down_decide(P, **options)


def test_the_search_gets_what_the_first_route_left_of_the_limit(monkeypatch):
    given = []

    class Search(hybrid_down.KripkeEnumBackend):
        def decide(self, formula, premises=(), timeout=0, **options):
            given.append(timeout)
            return super().decide(formula, premises, timeout=timeout, **options)

    monkeypatch.setattr(hybrid_down, "KripkeEnumBackend", Search)
    down_decide(Implies(Until(P, Q), Q), timeout=5000, max_worlds=1)
    assert 1 <= given[0] <= 5000
