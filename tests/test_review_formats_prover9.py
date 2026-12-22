"""Outside a list a Prover9 file holds commands: a command is read, skipped or refused by
name, and never taken for a formula. The expected readings follow the Prover9 manual: a block
``if(NAME). ... end_if.`` is input for the program of that name only."""

import pytest

from unicode_logic_kit.fol.nodes import Atom, Constant, Implies, Variable
from unicode_logic_kit.fol.prover9_input import Prover9ParsingError, parse_prover9_problem

A = Constant("a")


def read(text):
    return [(record.role, record.formula) for record in parse_prover9_problem(text)]


def test_a_file_of_the_prover9_gui_holds_the_formulas_of_its_lists():
    """The layout the GUI saves: the options of the two programs, then the lists."""
    assert read("""
        % Saved by Prover9-Mace4 Version 0.5, December 2007.
        set(ignore_option_dependencies). % GUI handles dependencies
        if(Prover9). % Options for Prover9
          assign(max_seconds, 60).
        end_if.
        if(Mace4).   % Options for Mace4
          assign(max_seconds, 60).
        end_if.
        formulas(assumptions).
          P(a).
        end_of_list.
        formulas(goals).
          Q(a).
        end_of_list.
    """) == [("assumptions", Atom("P", [A])), ("goals", Atom("Q", [A]))]


def test_conditional_input_is_read_for_prover9_and_skipped_for_mace4():
    text = ("if({}). set(prolog_style_variables). formulas(sos). P(X). end_of_list. end_if. "
            "formulas(sos). Q(X). end_of_list.")
    # Prover9's block belongs to the file, its flag included: X is a variable.
    assert read(text.format("Prover9")) == [
        ("sos", Atom("P", [Variable("x")])), ("sos", Atom("Q", [Variable("x")]))]
    # Mace4's does not: X is a constant by Prover9's default.
    assert read(text.format("Mace4")) == [("sos", Atom("Q", [Constant("X")]))]


@pytest.mark.parametrize("command", [
    "function_order([f, g])", "predicate_order([P, Q])", "lex([a, b])",
])
def test_a_term_ordering_says_nothing_about_the_formulas(command):
    assert read(f"{command}. formulas(sos). P(a). end_of_list.") == [("sos", Atom("P", [A]))]


@pytest.mark.parametrize("command", [
    'redeclare(implication, "IMPLIES")', "skolem([c1, c2])", "assoc_comm(f)", "commutative(f)",
    "list(weights)", "terms(t)", "clauses(sos)",
])
def test_a_command_that_is_not_read_is_refused_by_name(command):
    with pytest.raises(Prover9ParsingError, match="command .* is not supported") as caught:
        read(f"{command}. formulas(sos). P(a). end_of_list.")
    assert command in str(caught.value)


@pytest.mark.parametrize("text, message", [
    ("if(Prover9). P(a).", "not closed by 'end_if.'"),
    ("end_if. P(a).", "without an open"),
    ("if(Prover9). if(Mace4). end_if. end_if.", "nested"),
    ("if(Otter). P(a). end_if.", "conditional input"),
])
def test_conditional_input_that_is_not_well_formed_is_refused(text, message):
    with pytest.raises(Prover9ParsingError, match=message):
        read(text)


@pytest.mark.parametrize("statement, expected", [
    ("redeclare(a, a)", Atom("redeclare", [A, A])),
    ("list(a)", Atom("list", [A])),
    ("if(a)", Atom("if", [A])),
    ("end_if", Atom("end_if", [])),
])
def test_inside_a_list_the_same_words_are_names(statement, expected):
    assert read(f"formulas(sos). {statement}. end_of_list.") == [("sos", expected)]


def test_a_bare_formula_may_start_with_such_a_word():
    assert read("list(a) -> P(a).") == [("", Implies(Atom("list", [A]), Atom("P", [A])))]
