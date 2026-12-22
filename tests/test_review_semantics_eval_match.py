"""When two formulas are called the same, they are.

* The canonical form applies a law only where it holds: idempotence of ``∨`` and the renaming of
  a re-used variable fail under team semantics, the double fuzzy negation under the Gödel and the
  product t-norm.
* A symbol is matched as a whole: every occurrence of a predicate or none, a whole word of a
  text, and never a predicate that the caller declared to be another one.
* The solver level asks the chain of the logic the pair belongs to, within one budget.
"""

import json
import time

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.eval.canonical import canonicalize, exact_match
from unicode_logic_kit.eval.converses import converse_axioms, validate_converses
from unicode_logic_kit.eval.equivalence import equivalent
from unicode_logic_kit.eval.metric_hf import compute_fol_metrics
from unicode_logic_kit.eval.predicate_match import (
    align_symbols, aligned_exact_match, formulas_are_matched_identical, match_predicates)
from unicode_logic_kit.fol.nodes import And, Atom, Not, Or
from unicode_logic_kit.semantics.fuzzy import evaluate
from unicode_logic_kit.semantics.tarski import Structure
from unicode_logic_kit.semantics.team import team_models, team_satisfies

team = MSFLParser(dependence=True).parse
fuzzy = MSFLParser(fuzzy=True).parse
parse = MSFLParser().parse
TWO = Structure((0, 1))


# ---------------------------------------------------------------------------
# Team semantics
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, truth", [
    # {x=0, x=1} splits into two constant halves, and is not constant itself
    ("∀x (=(x) ∨ =(x))", True),
    ("∀x =(x)", False),
    ("∀x (=(x) ∧ =(x))", False),
    # y may not depend on x: one half gets y = 0, the other y = 1
    ("∀x (∃y/{x} (x = y) ∨ ∃y/{x} (x = y))", True),
    # The team of x = y ∈ {0, 1}. The second ∀x overwrites x, so z depends on the new x alone
    # and cannot be y; with a name of its own (∀u) the old x stays visible, and z := x is y.
    ("∀x ∃y (x = y ∧ ∀x ∃z/{y} (z = y))", False),
    ("∀x ∃y (x = y ∧ ∀u ∃z/{y} (z = y))", True),
    # the same with the slashed quantifier overwriting x itself
    ("∀x ∃y (x = y ∧ ∃x/{y} (x = y))", False),
    ("∀x ∃y (x = y ∧ ∃u/{y} (u = y))", True),
    # both together: false because the first is, however the two are ordered
    ("∀x ∃y (x = y ∧ (∀u ∃z/{y} (z = y) ∧ ∀x ∃z/{y} (z = y)))", False),
    ("∀x ∃y (x = y ∧ (∀x ∃z/{y} (z = y) ∧ ∀u ∃z/{y} (z = y)))", False),
])
def test_the_canonical_form_of_a_team_formula_has_its_truth_value(text, truth):
    formula = team(text)
    canonical = canonicalize(formula)
    assert team_models(TWO, formula) is truth
    assert team_models(TWO, canonical) is truth
    assert canonicalize(canonical) == canonical


def test_a_binder_over_a_free_variable_is_an_overwriting_one_too():
    # the team x = 0, x = 1 with x free: overwriting it hides the only copy of y
    formula = team("∃y (x = y ∧ ∀x ∃z/{y} (z = y))")
    apart = team("∃y (x = y ∧ ∀u ∃z/{y} (z = y))")
    both = ({"x": 0}, {"x": 1})
    for f, truth in ((formula, False), (apart, True)):
        assert team_satisfies(TWO, both, f) is truth
        assert team_satisfies(TWO, both, canonicalize(f)) is truth
    assert not exact_match(formula, apart)


@pytest.mark.parametrize("left, right, same", [
    ("∀x (=(x) ∨ =(x))", "∀x =(x)", False),
    ("∀x (=(x) ∨ =(x))", "∀y (=(y) ∨ =(y))", True),
    ("∀x (=(x) ∧ =(x))", "∀x =(x)", True),                  # one team for both conjuncts
    ("∀x (P(x) ∨ P(x))", "∀x P(x)", True),                  # a first-order disjunct is flat
    ("∀x ∃y (x = y ∧ ∀x ∃z/{y} (z = y))", "∀x ∃y (x = y ∧ ∀u ∃z/{y} (z = y))", False),
    ("∀x ∃y (x = y ∧ ∀x ∃z/{y} (z = y))", "∀v ∃w (v = w ∧ ∀v ∃u/{w} (u = w))", True),
    ("∀x ∃y (x = y ∧ ∀u ∃z/{y} (z = y))", "∀v ∃w (v = w ∧ ∀x ∃u/{w} (u = w))", True),
    # nothing below the second ∀x can see the overwritten value
    ("∀x ∃y (=(y) ∧ ∀x P(x))", "∀x ∃y (=(y) ∧ ∀u P(u))", True),
])
def test_two_team_formulas_match_only_with_the_same_overwriting(left, right, same):
    assert exact_match(team(left), team(right)) is same
    if not same:
        assert equivalent(team(left), team(right)).equivalent is not True


@pytest.mark.parametrize("tnorm, at_half", [
    ("lukasiewicz", 0.5),           # ¬x = 1 - x
    ("godel", 1.0),                 # ¬x is 0 for x > 0, and ¬0 = 1
    ("product", 1.0)])
def test_a_double_fuzzy_negation_cancels_only_where_it_is_the_identity(tnorm, at_half):
    twice, once = fuzzy("¬¬Tall(alice)"), fuzzy("Tall(alice)")
    degrees = {"Tall(alice)": 0.5}
    assert evaluate(twice, degrees, tnorm=tnorm) == at_half
    assert evaluate(canonicalize(twice, tnorm=tnorm), degrees, tnorm=tnorm) == at_half
    assert exact_match(twice, once, tnorm=tnorm) is (at_half == 0.5)
    # a classical negation is two-valued, whatever t-norm the fuzzy nodes are read with
    assert exact_match(parse("¬¬P"), parse("P"), tnorm=tnorm) is True


# ---------------------------------------------------------------------------
# Whole symbols
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("prediction, reference, matched", [
    # Win is nearest to Winner; BigWin stands in the reference and stays
    ("∀x (Win(x) → BigWin(x))", "∀x (Winner(x) → BigWin(x))", True),
    ("likes(alice, bob) ∧ dislikes(bob, alice)", "liked(alice, bob) ∧ dislikes(bob, alice)", True),
    # a swap: each name is replaced once, not the result of the other replacement
    ("abcd(x) ∧ abce(x)", "abcd(x) ∧ abce(x)", True),
])
def test_a_name_in_a_text_is_replaced_as_a_whole_word(prediction, reference, matched):
    assert match_predicates(prediction, reference) == reference
    assert formulas_are_matched_identical(prediction, reference) is matched


second_order = MSFLParser(second_order=True).parse
third_order = MSFLParser(third_order=True).parse


@pytest.mark.parametrize("read, prediction, reference", [
    # ∃Qq Qq is true in every structure, ∃Qq Qr only where Qr is
    (second_order, "∃Qq Qq", "∃Qq Qr"),
    (second_order, "∃Qq Qr", "∃Qq Qq"),
    # Qr would be captured by ∃Qq
    (second_order, "∃Qq (Qq ∧ Qr)", "∃Qr (Qr ∧ Qq)"),
    # one property here, two there
    (third_order, "Pos(Good) ∧ Good(alice)", "Pos(Good) ∧ Goody(alice)"),
    (third_order, "Pos(Good) ∧ Goody(alice)", "Pos(Good) ∧ Good(alice)"),
])
def test_a_predicate_is_renamed_at_every_occurrence_or_at_none(read, prediction, reference):
    left, right = read(prediction), read(reference)
    if prediction != "∃Qq (Qq ∧ Qr)":
        assert aligned_exact_match(left, right) is False
        assert equivalent(left, right).equivalent is not True
    else:
        # two free symbols of one role, Qr and Qq, under a binder of the other's name: the
        # alignment leaves the prediction as it is
        assert align_symbols(left, right) == left


@pytest.mark.parametrize("read, prediction, reference", [
    (second_order, "∃Qq ∀x (Qq(x) → Tall(x))", "∃Qq ∀x (Qq(x) → Taller(x))"),
    (third_order, "Pos(Good) ∧ Good(alice)", "Pos(Goods) ∧ Goods(alice)"),
    (third_order, "Pos(Good)", "Pos(Goods)"),
])
def test_a_free_predicate_is_still_aligned(read, prediction, reference):
    assert align_symbols(read(prediction), read(reference)) == read(reference)


# ---------------------------------------------------------------------------
# Declared converses
# ---------------------------------------------------------------------------

LOVED_BY = [(("LovedBy", 2), ("Loves", 2), (1, 0))]       # LovedBy(x, y) ↔ Loves(y, x)


@pytest.mark.parametrize("prediction, reference, expected", [
    ("Loves(alice, bob)", "LovedBy(alice, bob)", False),        # means Loves(bob, alice)
    ("Loves(alice, bob)", "LovedBy(bob, alice)", True),
    ("∀x Loves(x, x)", "∀x LovedBy(x, x)", True),
    ("Loves(alice, bob) ∧ Tal(bob)", "LovedBy(alice, bob) ∧ Tall(bob)", False),
])
def test_a_declared_predicate_is_not_matched_by_name(prediction, reference, expected):
    for method in ("solver", "auto"):
        result = equivalent(parse(prediction), parse(reference), method=method,
                            converses=LOVED_BY)
        assert result.equivalent is expected
        assert result.method_used == "solver_modulo_converses"
    if expected is False:
        assert result.partial_credit_components["s3"] is False      # not matched by name either
    scores = compute_fol_metrics([prediction], [reference], converses=LOVED_BY)
    assert scores["equivalence_accuracy"] == float(expected)


def test_other_names_are_still_aligned_next_to_a_declaration():
    result = equivalent(parse("Loves(alice, bob) ∧ Tal(bob)"),
                        parse("Loves(alice, bob) ∧ Tall(bob)"), converses=LOVED_BY)
    assert (result.equivalent, result.method_used) == (True, "predicate_align")


def test_a_declaration_read_back_from_json_is_the_same_declaration():
    read_back = json.loads(json.dumps(LOVED_BY))
    assert read_back == [[["LovedBy", 2], ["Loves", 2], [1, 0]]]
    validate_converses(read_back)
    assert converse_axioms(read_back) == converse_axioms(LOVED_BY)
    assert equivalent(parse("Loves(alice, bob)"), parse("LovedBy(bob, alice)"),
                      converses=read_back).equivalent is True


@pytest.mark.parametrize("bad", [
    "LovedBy", ("LovedBy", "Loves", (1, 0)), (("LovedBy", 2), ("Loves", 2)),
    (("LovedBy", 2), ("Loves", 2), None), (("LovedBy", "2"), ("Loves", "2"), (1, 0)),
    ((1, 2), (2, 2), (1, 0)), (("LovedBy", 2), ("Loves", 2), ("1", "0"))])
def test_anything_else_is_no_declaration(bad):
    with pytest.raises(ValueError, match="is no declaration"):
        validate_converses([bad])


# ---------------------------------------------------------------------------
# The solver level
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("mode, left, right, expected", [
    ({"modal": True}, "@i (P ∧ Q)", "@i P ∧ @i Q", True),
    ({"modal": True}, "@i P", "P", False),                      # i need not name the world
    ({"modal": True}, "P □→ Q", "¬Q □→ ¬P", False),             # no contraposition
    ({"modal": True}, "□(P ∧ Q)", "□P ∧ □Q", True),
    ({"modal": True}, "□P", "P", False),
    ({"lambek": True}, "(A • B) • C", "A • (B • C)", True),     # an associative product
    ({"lambek": True}, "A • B", "B • A", False),                # and not a commutative one
    ({"linear": True}, "A ⊗ B", "B ⊗ A", True),
    ({"linear": True}, "A ⊗ A", "A", False),                    # no contraction
])
def test_a_pair_is_decided_by_the_chain_of_its_logic(mode, left, right, expected):
    read = MSFLParser(**mode).parse
    result = equivalent(read(left), read(right), method="solver")
    assert result.equivalent is expected
    assert (result.counterexample is not None) or expected or "lambek" in mode or "linear" in mode


@pytest.mark.parametrize("text", ["@i P", "P □→ Q", "□P"])
def test_a_declared_converse_is_refused_outside_the_classical_route(text):
    formula = MSFLParser(modal=True).parse(text)
    with pytest.raises(NotImplementedError, match="converses is not supported for"):
        equivalent(formula, Not(formula), converses=LOVED_BY)
    with pytest.raises(NotImplementedError, match="converses is not supported for"):
        compute_fol_metrics([text], [f"¬({text})"], converses=LOVED_BY)


def _pigeonhole(pigeons, holes):
    """Every pigeon is in a hole and no two share one: contradictory, by an exponential search."""
    def sits(p, h):
        return Atom(f"P{p}H{h}", ())

    out = None
    for p in range(pigeons):
        some = sits(p, 0)
        for h in range(1, holes):
            some = Or(some, sits(p, h))
        out = some if out is None else And(out, some)
    for h in range(holes):
        for p in range(pigeons):
            for q in range(p):
                out = And(out, Not(And(sits(p, h), sits(q, h))))
    return out


def test_the_budget_reaches_the_modal_search():
    from unicode_logic_kit.fol.nodes import Diamond

    # ◇ of a contradiction is a contradiction, so the pair is equivalent. The tableau runs far
    # past the budget (over 30 s when measured); the route after it may still find the proof
    hard, false = Diamond(_pigeonhole(4, 3)), And(Atom("P", ()), Not(Atom("P", ())))
    start = time.perf_counter()
    result = equivalent(hard, false, method="solver", timeout=300)
    assert time.perf_counter() - start < 5.0
    assert result.equivalent is not False
