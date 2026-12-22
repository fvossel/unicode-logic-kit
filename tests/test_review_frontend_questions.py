"""``api.countermodel`` and ``check_consistency`` ask the question that ``api.prove`` answers.

The three prepare a question in one place: the logic decides the backends, a logic the kit does
not know is refused, a :class:`~unicode_logic_kit.logic.Sentence` brings its side axioms, and a
refutation is reported as one whether or not there is a model to show. Every expected value is
derived by hand next to the case.
"""
import pytest

from unicode_logic_kit import MSFLParser, api
from unicode_logic_kit.__main__ import main
from unicode_logic_kit.atp.protocol import PROVED, REFUTED, UNKNOWN, Verdict
from unicode_logic_kit.fol.nodes import Atom, Constant, LinearImplies, Tensor
from unicode_logic_kit.logic import FOL, MSFOL
from unicode_logic_kit.mcp import server

_plain = MSFLParser().parse
_modal = MSFLParser(modal=True).parse
_sorted = MSFLParser(many_sorted=True).parse

#: (id, logic label, formula, premises): each entailment fails, for the stated reason.
INVALID = [
    # Strengthening the antecedent: the nearest P-world has Q and not R, a farther one has P and
    # R and not Q.
    ("conditional", "auto", _modal("(P ∧ R) □→ Q"), [_modal("P □→ Q")]),
    # A world without P that sees one with P forces neither P nor ¬P, hence ¬¬P and not P.
    ("intuitionistic", "intuitionistic", _plain("¬¬P → P"), []),
    ("intuitionistic-lem", "intuitionistic", _plain("P ∨ ¬P"), []),
    # Weakening, the paradox that relevant logics are made to refuse.
    ("relevant", "relevant", _plain("P → (Q → P)"), []),
    # The world named i has P, the current one has not.
    ("hybrid", "auto", _modal("@i P → P"), []),
    # K: a world with no successor satisfies □P, and P is false there.
    ("modal", "auto", _modal("□P → P"), []),
    # Two elements, one of them a P.
    ("fol", "auto", _plain("∃x P(x) → ∀x P(x)"), []),
]


@pytest.mark.parametrize("logic, formula, premises", [case[1:] for case in INVALID],
                         ids=[case[0] for case in INVALID])
def test_a_countermodel_is_found_wherever_prove_refutes_with_one(logic, formula, premises):
    verdict = api.prove(formula, premises, logic=logic)
    assert verdict.status == REFUTED and verdict.countermodel is not None
    found = api.countermodel(formula, premises, logic=logic)
    assert found.found is True and found.model is not None
    assert found.explanation_nl


#: Valid in the logic it is asked in, so there is no countermodel.
VALID = [
    ("conditional", "auto", _modal("P □→ P"), []),          # the nearest P-worlds are P-worlds
    ("intuitionistic", "intuitionistic", _plain("P → ¬¬P"), []),
    ("relevant", "relevant", _plain("P → P"), []),
    ("hybrid", "auto", _modal("@i i"), []),                 # the world named i is named i
    ("fol", "auto", _plain("P(a) → ∃x P(x)"), []),
]


@pytest.mark.parametrize("logic, formula, premises", [case[1:] for case in VALID],
                         ids=[case[0] for case in VALID])
def test_no_countermodel_of_a_valid_formula(request, logic, formula, premises):
    # The searches for conditional and relevant logic are bounded and prove nothing.
    status = api.prove(formula, premises, logic=logic).status
    assert status == (UNKNOWN if request.node.callspec.id in ("conditional", "relevant") else PROVED)
    assert api.countermodel(formula, premises, logic=logic).found is False


@pytest.mark.parametrize("label", ["nonsense", "FOL", "Modal", ""])
def test_a_logic_the_kit_does_not_know_is_refused_by_every_verb(label):
    formula = _plain("P → Q")
    for ask in (api.prove, api.countermodel):
        with pytest.raises(ValueError, match="logic"):
            ask(formula, logic=label)
    for answer in (server.prove("P → Q", logic=label),
                   server.find_countermodel("P → Q", logic=label),
                   server.check_consistency(["P → Q"], logic=label)):
        assert answer["error"]["type"] == "ValueError"


def test_a_backend_of_another_logic_is_refused_by_name():
    with pytest.raises(ValueError, match="countermodel: backend 'z3' does not support logic 'modal'"):
        api.countermodel(_modal("□P → P"), backends=["z3"])


class TestSentences:
    """``FOL(MSFOL(f))`` is the unsorted image of ``f`` with the axioms that its sorts owe."""

    def test_as_the_goal(self):
        # Some human is an M: Human = {0} and no M is a countermodel.
        assert api.countermodel(FOL(MSFOL(_sorted("∃x:Human M(x)")))).found is True

    def test_as_a_premise(self):
        # The premise is ∃x (Human(x) ∧ M(x)), which has ∃x M(x) for a consequence.
        premise = FOL(MSFOL(_sorted("∃x:Human M(x)")))
        assert api.countermodel(_plain("∃x M(x)"), [premise]).found is False
        assert api.countermodel(_plain("∀x M(x)"), [premise]).found is True

    def test_the_side_axioms_take_part(self):
        # All humans are M, so some human is: valid because the sort is not empty. The image
        # alone has the empty Human for a countermodel.
        sentence = FOL(MSFOL(_sorted("(∀x:Human M(x)) → ∃x:Human M(x)")))
        assert api.countermodel(sentence).found is False
        assert api.countermodel(sentence.term).found is True


def _linear(name):
    return Atom(name, ())


class TestARefutationWithoutAModel:
    """A finished proof search in linear logic refutes a formula and has no model to show."""

    def test_the_reason_says_so(self):
        # A ⊸ (A ⊗ A) would copy the resource A.
        a = _linear("A")
        formula = LinearImplies(a, Tensor(a, a))
        assert api.prove(formula, logic="ill").status == REFUTED
        answer = api.countermodel(formula, logic="ill")
        assert answer.found is False and "does not hold" in answer.reason

    def test_a_derivable_formula_has_no_such_reason(self):
        a = _linear("A")
        answer = api.countermodel(LinearImplies(a, a), logic="ill")
        assert answer.found is False and answer.reason is None


class TestConsistency:
    @pytest.mark.parametrize("formulas, logic", [
        # i has P and sees itself.
        (["@i P", "◇i"], "auto"),
        # One world with P and Q.
        (["P □→ Q", "P"], "auto"),
        # Relevant logic has points at which a formula and its negation both hold.
        (["P", "¬P"], "relevant"),
        (["∃x P(x)", "∃x ¬P(x)"], "auto"),
        (["◇P", "◇¬P"], "auto"),
    ], ids=["hybrid", "conditional", "relevant", "fol", "modal"])
    def test_formulas_with_a_model_are_consistent(self, formulas, logic):
        answer = server.check_consistency(formulas, logic=logic)
        assert answer["ok"] is True and answer["consistent"] is True
        assert answer["method"] == "model"

    @pytest.mark.parametrize("formulas, logic", [
        (["P", "¬P"], "auto"),
        (["P", "¬P"], "intuitionistic"),
        (["∀x P(x)", "∃x ¬P(x)"], "auto"),
        (["□P", "◇¬P"], "auto"),
        (["@i P", "@i ¬P"], "auto"),
    ], ids=["fol", "intuitionistic", "quantified", "modal", "hybrid"])
    def test_a_contradiction_is_inconsistent(self, formulas, logic):
        assert server.check_consistency(formulas, logic=logic)["consistent"] is False

    def test_a_refuted_contradiction_without_a_model_is_consistency(self, monkeypatch):
        """That the premises do not entail a contradiction is what consistency means; a model is
        the evidence for it, not a condition."""
        from unicode_logic_kit.atp import protocol

        def refuse(name, formula, premises, **options):
            return Verdict(REFUTED, name, logic="fol")

        monkeypatch.setattr(protocol, "run_backend", refuse)
        monkeypatch.setattr(api, "run_backend", refuse)
        answer = server.check_consistency(["P(a)"])
        assert answer["consistent"] is True and answer["method"] == "refuted contradiction"

    @pytest.mark.parametrize("logic", ["ill", "lambek"])
    def test_a_logic_without_a_contradiction_is_never_called_consistent(self, logic):
        # The Lambek calculus and linear logic refuse classical connectives by name.
        assert server.check_consistency(["P", "¬P"], logic=logic)["consistent"] is None


def test_a_constant_and_its_countermodel_survive_the_shared_preparation():
    """P(a) does not follow from P(b): a and b are two elements."""
    formula, premise = Atom("P", (Constant("a"),)), Atom("P", (Constant("b"),))
    assert api.countermodel(formula, [premise]).found is True


class TestTheLogicOfACountermodelOnTheCommandLine:
    def test_the_label_is_passed_on(self, capsys):
        # ¬¬P → P is a classical tautology and no intuitionistic one.
        assert main(["countermodel", "¬¬P → P"]) != 0
        assert "found: False" in capsys.readouterr().out
        assert main(["countermodel", "¬¬P → P", "--logic", "intuitionistic"]) == 0
        assert "found: True" in capsys.readouterr().out

    def test_an_unknown_label_is_an_input_error(self, capsys):
        assert main(["countermodel", "P", "--logic", "nonsense"]) == 3
        assert "nonsense" in capsys.readouterr().err
