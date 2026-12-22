"""What the backends and the proof reader take over from the modules they are built on.

The cause of an unknown answer comes from the calculus that gave it, and the record of a text's
symbols from the TPTP reader.
"""

import pytest

from unicode_logic_kit import api
from unicode_logic_kit.atp.protocol import run_backend
from unicode_logic_kit.atp.tstp import parse_tstp_derivation
from unicode_logic_kit.atp.tstp_check import check_tstp_derivation
from unicode_logic_kit.fol.nodes import (
    And, Atom, Box, CommonKnowledge, Constant, Diamond, Implies, Not,
)
from unicode_logic_kit.fol.tptp_input import parse_tptp_formula

A, B = Constant("a"), Constant("b")
P, Q = Atom("P", []), Atom("Q", [])


# --- what an unknown answer of a tableau or of resolution says ------------------------------------------

def test_a_search_that_ended_does_not_blame_its_budget():
    # P → C_a P fails in the model where an a-successor of a P-world lacks P. The tableau has no rule for
    # common knowledge, so it finds an open branch whose model is none of the formula's; more worlds or
    # steps change nothing about that.
    formula = Implies(P, CommonKnowledge((A,), P))
    for options in ({}, {"max_worlds": 4000}):
        verdict = run_backend("modal-tableau", formula, **options)
        assert (verdict.status, verdict.reason) == ("unknown", "unsupported")
        assert "common knowledge" in verdict.detail and "budget" not in verdict.detail


def test_a_search_that_hit_its_bound_says_so():
    # ◇P ∧ ◇Q is satisfied by a world with two successors, so its negation is invalid; one world is too few
    # to see that.
    formula = Not(And(Diamond(P), Diamond(Q)))
    assert run_backend("modal-tableau", formula).status == "refuted"
    verdict = run_backend("modal-tableau", formula, max_worlds=1)
    assert (verdict.status, verdict.reason) == ("unknown", "bound_hit")
    assert "max_worlds" in verdict.detail


@pytest.mark.parametrize("backend", ["resolution", "modal-tableau"])
def test_a_formula_that_was_not_read_to_its_end_is_named_by_its_depth(backend):
    from unicode_logic_kit.atp.protocol import get_backend

    formula = P
    for _ in range(3000):
        formula = Not(formula)
    # Asked directly, without the large stack that run_backend reads a deep formula on.
    verdict = get_backend(backend).decide(formula, [P])
    assert (verdict.status, verdict.reason) == ("unknown", "bound_hit")
    assert "levels deep" in verdict.detail and "recursion limit" in verdict.detail


# --- one derivation is one text ---------------------------------------------------------------------------

def test_two_predicates_of_a_derivation_never_become_one():
    # foo and 'Foo' are two words of TPTP: {0} with foo = {0} and 'Foo' empty satisfies both leaves, so
    # nothing follows from them. Capitalised, they would be Foo(a) and ¬Foo(a).
    derivation = parse_tstp_derivation(
        "fof(f1, axiom, foo(a), file(x, f1)).\n"
        "fof(f2, axiom, ~'Foo'(a), file(x, f2)).\n"
        "fof(f3, plain, $false, inference(resolution, [], [f1, f2])).\n")
    assert [step.formula is None for step in derivation.steps] == [False, True, False]
    assert derivation.steps[1].formula_text == "~'Foo'(a)"
    premises = [parse_tptp_formula("foo(a)"), parse_tptp_formula("~'Foo'(a)")]
    result = check_tstp_derivation(derivation, premises, query="refutation")
    assert not result.verified and not result.refuted


@pytest.mark.parametrize("first, second", [("foo(a)", "foo(b)"), ("foo(a)", "'foo'(b)"), ("'Foo'(a)", "'Foo'(b)")])
def test_one_predicate_may_be_written_in_both_ways_tptp_has_for_it(first, second):
    # 'foo' and foo are one word; 'Foo' alone meets no other spelling.
    steps = parse_tstp_derivation(f"fof(f1, axiom, {first}).\nfof(f2, axiom, {second}).\n").steps
    assert [step.formula for step in steps] == [Atom("Foo", [A]), Atom("Foo", [B])]


def test_two_derivations_are_two_texts():
    # The record belongs to one derivation: what one calls foo says nothing about 'Foo' in the next.
    for text in ("foo(a)", "'Foo'(a)"):
        assert parse_tstp_derivation(f"fof(f1, axiom, {text}).").steps[0].formula == Atom("Foo", [A])


def test_box_formulas_are_still_proved():
    # □(P → Q) → (□P → □Q) is the axiom K.
    axiom = Implies(Box(Implies(P, Q)), Implies(Box(P), Box(Q)))
    assert api.prove(axiom, backends=["modal-tableau"]).status == "proved"
