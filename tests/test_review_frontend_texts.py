"""How a text becomes a term of a logic, and what a text that is handed back reads as.

The logic of a term decides how its text is read (:func:`unicode_logic_kit.api.parse_term`), the
same way for the command line and for the MCP tool. The other way round, a text that an answer
hands back is one the kit reads back as the same formula: a predicate that starts in lower case
is a function to the grammar, and a lower-case propositional letter under ``◇`` a nominal, so
such symbols are renamed, and the answer says which. The expected formulas are written as nodes.
"""
import json

import pytest

from unicode_logic_kit import MSFLParser, api
from unicode_logic_kit.__main__ import main
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Diamond, Function, Implies, Not, Or, Quantifier, Variable)
from unicode_logic_kit.mcp import server

X = Variable("x")


def _cli(capsys, *argv):
    code = main(list(argv))
    printed = capsys.readouterr()
    return code, printed.out, printed.err


# ---------------------------------------------------------------------------
# From the text to the term
# ---------------------------------------------------------------------------

class TestTheLogicDecidesHowATextIsRead:
    def test_the_circled_plus_is_one_connective_per_logic(self):
        classical = api.parse_term("P ⊕ Q", "fol").formula
        fuzzy = api.parse_term("P ⊕ Q", "fuzzy").formula
        assert type(classical).__name__ == "Xor"
        assert type(fuzzy).__name__ != "Xor"
        assert fuzzy == MSFLParser(fuzzy=True).parse("P ⊕ Q")

    def test_an_equation_sign_with_two_arguments_is_a_dependence_atom_in_team_semantics(self):
        team = api.parse_term("=(x, y)", "team")
        assert team.ok and team.dialect == "dependence"
        assert type(team.formula).__name__ == "Dependence"

    def test_a_concept_a_box_and_a_casl_text_are_no_formulas(self):
        from unicode_logic_kit.dl import parse_concept
        from unicode_logic_kit.drt import parse_drs

        assert api.parse_term("A ⊓ ∃r.B", "alc").formula == parse_concept("A ⊓ ∃r.B")
        assert api.parse_term("[x | Farmer(x)]", "drs").formula == parse_drs("[x | Farmer(x)]")
        assert api.parse_term("spec S = end", "casl").formula == "spec S = end"

    @pytest.mark.parametrize("logic", ["modal", "qml"])
    def test_sorted_quantifiers_are_read_under_modal_operators(self, logic):
        read = api.parse_term("□∀x:Human P(x)", logic)
        assert read.ok
        assert read.formula == MSFLParser(many_sorted=True, modal=True).parse("□∀x:Human P(x)")

    @pytest.mark.parametrize("text, logic", [
        ("∃x Farmer(x)", "drs"), ("∀x P(x)", "alc"), ("∀ P(x)", "fuzzy"), ("P(", "fol")])
    def test_a_text_of_another_logic_is_a_failed_parse(self, text, logic):
        read = api.parse_term(text, logic)
        assert read.ok is False and read.errors and read.formula is None

    def test_an_unknown_dialect_is_refused(self):
        with pytest.raises(ValueError, match="unknown hint"):
            api.parse_term("P", "fol", dialect="klingon")

    @pytest.mark.parametrize("text, logic, target", [
        ("P ⊕ Q", "fuzzy", "msfol"),
        ("[x | Farmer(x)]", "drs", "fol"),
        ("□∀x:Human P(x)", "qml", "fol"),
        ("A ⊓ ∃r.B", "alc", "fol"),
    ])
    def test_the_command_line_and_the_server_read_the_same_term(self, capsys, text, logic, target):
        code, out, _ = _cli(capsys, "translate", text, "--from", logic, "--to-logic", target,
                            "--json")
        assert code == 0
        assert json.loads(out)["result"] == server.translate(text, logic, target)["result"]

    def test_the_command_line_refuses_a_formula_where_a_box_is_due(self, capsys):
        code, out, err = _cli(capsys, "translate", "∃x Farmer(x)", "--from", "drs",
                              "--to-logic", "fol")
        assert code == 3 and not out and err


# ---------------------------------------------------------------------------
# From the term to a text
# ---------------------------------------------------------------------------

def _reads_back(answer, formula):
    """The text of ``answer`` parses to ``formula`` after the stated renamings are undone."""
    from unicode_logic_kit.eval.canonical import _alpha_normalize

    read = api.parse_any(answer.texts[0], hint=answer.dialect).formula
    undo = answer.renamed

    def walk(node):
        node = node.map_children(walk)
        if isinstance(node, Atom):
            return Atom(undo.get(node.predicate, node.predicate), node.args)
        if isinstance(node, Function):
            return Function(undo.get(node.name, node.name), node.args)
        if isinstance(node, Constant):
            return Constant(undo.get(node.name, node.name))
        return node

    assert _alpha_normalize(walk(read)) == _alpha_normalize(formula)


@pytest.mark.parametrize("formula", [
    Quantifier("∀", X, Implies(Atom("Human", (X,)), Atom("mortal", (X,)))),
    Diamond(And(Atom("human", ()), Atom("A", ()))),
    Quantifier("∃", X, Atom("hasChild", (X, Constant("alice")))),
    Or(Not(Atom("ts0", ())), Atom("P", ())),
    # The two names differ in the case of the first letter only.
    And(Atom("hasChild", (Constant("bob"),)), Atom("HasChild", (Constant("bob"),))),
], ids=["predicate", "letter-under-a-diamond", "role", "letter", "two-names"])
def test_a_symbol_the_grammar_reads_as_another_kind_is_renamed_and_stated(formula):
    answer = api._readable_texts([formula])
    assert answer.reads_back is True and answer.renamed
    _reads_back(answer, formula)


def test_a_formula_that_reads_back_as_it_is_printed_needs_no_note():
    formula = MSFLParser().parse("∀x (Human(x) → Mortal(x))")
    answer = api._readable_texts([formula])
    assert answer.texts == ("∀x (Human(x) → Mortal(x))",) and answer.notes() == {}


def test_one_symbol_has_one_name_in_all_formulas_of_an_answer():
    """``p`` is one predicate in the formula and in its axiom, so it has one new name."""
    formula, axiom = Atom("p", (Constant("bob"),)), Quantifier("∃", X, Atom("p", (X,)))
    answer = api._readable_texts([formula, axiom])
    (new,) = answer.renamed
    assert answer.renamed == {new: "p"}
    assert answer.texts[0].startswith(new + "(") and new + "(x)" in answer.texts[1]


def test_a_text_that_only_one_dialect_reads_as_the_formula_names_the_dialect():
    """``P ⊕ Q`` is a classical exclusive or to detection, so the text of the strong
    Łukasiewicz disjunction has to go with the fuzzy dialect."""
    formula = MSFLParser(fuzzy=True).parse("∀x (P(x) ⊕ Q(x))")
    answer = api._readable_texts([formula])
    assert answer.notes() == {"read_with": answer.dialect} and answer.dialect in ("fl", "msfl")
    assert api.parse_any(answer.texts[0], hint=answer.dialect).formula == formula
    assert api.parse_any(answer.texts[0]).formula != formula


class TestTheAnswersOfTheServer:
    def test_a_satisfiable_concept_stays_satisfiable_through_its_text(self):
        # Two r-successors, one in human and A, one in human and not A: a model of three
        # elements. Read as a nominal, "human" would name one world, and the two would be one.
        concept = "∃r.(human ⊓ A) ⊓ ∃r.(human ⊓ ¬A)"
        answer = server.translate(concept, "alc", "modal")
        assert list(answer["renamed"].values()) == ["human"]
        assert server.check_consistency([answer["unicode"]])["consistent"] is True

    def test_the_clause_form_of_a_disjunction_goes_into_the_truth_table(self):
        # (P ∧ Q) ∨ R has the five models of R, and P ∧ Q without R: the clause form is
        # equisatisfiable, so it is satisfiable, and it is no tautology.
        text = server.normalize("(P ∧ Q) ∨ R", "tseitin_cnf")["unicode"]
        table = server.truth_table(text)
        assert table["ok"] and table["is_satisfiable"] is True and table["is_tautology"] is False

    def test_a_role_becomes_a_predicate_that_the_next_tool_reads(self):
        answer = server.translate("Human ⊓ ∃hasChild.Doctor", "alc", "fol")
        assert list(answer["renamed"].values()) == ["hasChild"]
        checked = server.check_formula(answer["unicode"])
        assert checked["parseable"] is True
        assert checked["predicates"] == ["Doctor/1", "HasChild/2", "Human/1"]


# ---------------------------------------------------------------------------
# What the command line prints of a translation
# ---------------------------------------------------------------------------

def test_the_command_line_prints_the_axioms_the_result_needs(capsys):
    # All humans are M, so some human is: valid in many-sorted logic, where a sort is not empty.
    # The unsorted image has that as an axiom and is no theorem without it.
    code, out, _ = _cli(capsys, "translate", "(∀x:Human M(x)) → ∃x:Human M(x)",
                        "--from", "msfol", "--to-logic", "fol")
    lines = dict.fromkeys(line.split(": ")[0] for line in out.splitlines())
    result = next(l[len("result: "):] for l in out.splitlines() if l.startswith("result: "))
    axioms = [l[len("axiom: "):] for l in out.splitlines() if l.startswith("axiom: ")]
    assert code == 0 and "axiom" in lines and len(axioms) == 1
    formula, premises = api.parse_any(result).formula, [api.parse_any(a).formula for a in axioms]
    assert api.prove(formula).status == "refuted"
    assert api.prove(formula, premises).status == "proved"


def test_the_command_line_states_a_renamed_symbol(capsys):
    code, out, _ = _cli(capsys, "translate", "∃hasChild.Doctor", "--from", "alc",
                        "--to-logic", "fol")
    assert code == 0
    renamed = [l for l in out.splitlines() if l.startswith("renamed: ")]
    assert len(renamed) == 1 and renamed[0].endswith(" stands for hasChild")


# ---------------------------------------------------------------------------
# Deeply nested texts
# ---------------------------------------------------------------------------

class TestADeeplyNestedTextIsReadLikeAnyOther:
    def test_through_the_facade(self):
        # A conjunction of 900 bracketed pairs is nested 900 deep.
        text = "(" * 900 + "P(alice)" + " ∧ P(alice))" * 900
        read = api.parse_any(text, hint="fol")
        assert read.ok, read.errors
        depth, node = 0, read.formula
        while isinstance(node, And):
            depth, node = depth + 1, node.left
        assert depth == 900 and node == Atom("P", (Constant("alice"),))

    def test_an_exhausted_limit_is_not_reported_as_a_syntax_error(self, monkeypatch):
        """The parser never gets room here: the message says what ran out, and names no token."""
        def exhausted(*args, **kwargs):
            raise RecursionError("maximum recursion depth exceeded")

        monkeypatch.setattr(api, "_parse_any", exhausted)
        read = api.parse_any("P")
        assert read.ok is False and len(read.errors) == 1
        assert "nested more deeply" in read.errors[0]["message"]
        assert "SYNTAX" not in read.errors[0]["message"]
