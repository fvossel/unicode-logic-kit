"""A route that reads atoms as propositional letters refuses an atom that holds a cardinality term.

``|{x : P(x)}| ≥ 2`` is true or false by what ``P`` is and by the domain. As a letter keyed by its text it
would be unrelated to ``|{y : P(y)}| ≥ 2``, the same statement with another bound variable, and the
implication between the two would be refuted.
"""

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.atp.kripke_enum import KripkeEnumBackend, modal_enum_countermodel, modal_enum_search
from unicode_logic_kit.atp.lj import int_decide, int_prove
from unicode_logic_kit.atp.ltl_tableau import (
    LTLTrace, LtlTableauBackend, ltl_countermodel, ltl_decide, ltl_trace_satisfies, ltl_valid,
)
from unicode_logic_kit.atp.modal_tableau import is_modal_valid, modal_countermodel, modal_decide
from unicode_logic_kit.fol.nodes import Always, And, Atom, Box, Diamond, Implies, Not, Or

parse = MSFLParser().parse
RAIN = Atom("Rain", ())

# Valid in every structure: the bound variable has another name; P(x) ∧ P(x) says P(x); two elements are
# at least one; and every set has at least no element.
VALID = [
    "|{x : P(x)}| ≥ 2 → |{y : P(y)}| ≥ 2",
    "|{x : P(x) ∧ P(x)}| ≥ 2 → |{x : P(x)}| ≥ 2",
    "|{x : P(x)}| ≥ 2 → |{x : P(x)}| ≥ 1",
    "|{x : P(x)}| ≥ 0",
]


@pytest.mark.parametrize("text", VALID)
def test_no_route_answers_about_a_counting_atom_as_if_it_were_a_letter(text):
    formula = parse(text)
    for decide in (modal_decide, is_modal_valid, modal_countermodel, ltl_decide, ltl_valid,
                   ltl_countermodel, int_decide):
        with pytest.raises(NotImplementedError, match="cardinality"):
            decide(formula)
    with pytest.raises(NotImplementedError, match="cardinality"):
        int_prove([], formula)
    with pytest.raises(NotImplementedError, match="cardinality"):
        ltl_trace_satisfies(formula, LTLTrace(prefix=(), cycle=(frozenset(),)))
    result = modal_enum_search(formula, max_worlds=1)
    assert result.model is None and not result.exhausted and "cardinality" in result.unsupported
    assert modal_enum_countermodel(formula, max_worlds=1) is None


@pytest.mark.parametrize("wrap", [
    Box, Diamond, Not, Always, lambda f: And(RAIN, f), lambda f: Or(f, Not(RAIN)),
    lambda f: Implies(And(RAIN, Not(RAIN)), f),
], ids=["box", "diamond", "not", "always", "and", "or", "behind a contradiction"])
def test_the_whole_formula_is_scanned_before_the_search(wrap):
    formula = wrap(parse("|{x : P(x)}| ≥ 2"))
    with pytest.raises(NotImplementedError, match="cardinality"):
        modal_decide(formula)
    assert "cardinality" in modal_enum_search(formula, max_worlds=1).unsupported


@pytest.mark.parametrize("backend", [KripkeEnumBackend(), LtlTableauBackend()], ids=lambda b: b.name)
def test_a_backend_says_unsupported(backend):
    verdict = backend.decide(parse(VALID[0]))
    assert (verdict.status, verdict.reason) == ("unknown", "unsupported")
    assert "cardinality" in verdict.detail


def test_the_enumeration_refuses_identity_before_it_looks_at_a_model():
    # the first disjunct is true in the first model already, so the evaluation of a candidate need not
    # come to the identity: the refusal must not depend on that
    formula = Or(Or(RAIN, Not(RAIN)), parse("a = b"))
    result = modal_enum_search(formula, max_worlds=1)
    assert result.unsupported is not None and result.checked == 0
