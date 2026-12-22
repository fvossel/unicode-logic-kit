"""The dialect of a text is nominated by what its reader knows, and a repair renames whole names."""

import pytest

from unicode_logic_kit import api
from unicode_logic_kit.fol import latex_input
from unicode_logic_kit.fol.dialect_detect import detect_dialects
from unicode_logic_kit.fol.dialect_repair import repair_formula
from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Count, Function, Iff, Implies, Lambda, LambdaVar, Not, Number, Or, Quantifier,
    Variable, Xor,
)
from unicode_logic_kit.fol.sanitize import NameMapping

X, A, B = Variable("x"), Constant("a"), Constant("b")
P, Q = Atom("P", ()), Atom("Q", ())
PA, QA = Atom("P", (A,)), Atom("Q", (A,))


# ---------------------------------------------------------------------------
# LaTeX
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, formula", [
    (r"P \wedge Q", And(P, Q)), (r"P \land Q", And(P, Q)),
    (r"P \vee Q", Or(P, Q)),
    (r"P \implies Q", Implies(P, Q)), (r"P \to Q", Implies(P, Q)),
    (r"P \iff Q", Iff(P, Q)),
    (r"P \oplus Q", Xor(P, Q)),
    (r"x \neq y", Atom("≠", (X, Variable("y")))), (r"x \leq y", Atom("≤", (X, Variable("y")))),
    (r"\top", Atom("$true", ())), (r"\bot", Atom("$false", ())),
    (r"Has\_part(x)", Atom("Has_part", (X,))),
])
def test_a_latex_command_nominates_the_latex_reader(text, formula):
    assert detect_dialects(text)[0] == "latex"
    result = api.parse_any(text)
    assert (result.dialect, result.formula) == ("latex", formula)


@pytest.mark.parametrize("node", [
    Atom("≠", (X, Variable("y"))), Xor(P, Q), Lambda(LambdaVar("x"), Atom("P", (LambdaVar("x"),))),
    Count("ge", Number(2), X, Atom("P", (X,))), Quantifier("∀", X, Atom("Is_a", (X, X))),
    Atom("Is_a", (X, X)),
])
def test_the_latex_the_kit_writes_is_detected(node):
    result = api.parse_any(node.to_latex())
    assert (result.dialect, result.formula) == ("latex", node)


def test_every_command_of_the_reader_is_a_signal():
    commands = [f"\\{name}" for name in (*latex_input._CONTROL_SEQUENCES, *latex_input._SPACING_LETTER)]
    commands += [source for source, _ in latex_input._MULTI_TOKEN if "\\" in source]
    missed = [c for c in commands if detect_dialects(f"P {c} Q")[0] != "latex"]
    assert missed == []


@pytest.mark.parametrize("text", ["P \\topic Q", "A\\B", "A \\ (B \\ C)"])
def test_another_backslash_is_no_latex(text):
    # \topic is no command of the reader, and the Lambek mode writes a bare backslash.
    assert detect_dialects(text) == ("unicode",)


# ---------------------------------------------------------------------------
# Prover9 and TPTP
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, formula", [
    ("-P(a)", Not(PA)), ("- P(a)", Not(PA)), ("--P(a)", Not(Not(PA))), ("-(P(a))", Not(PA)),
    ("P(a) <- Q(a)", Implies(QA, PA)),                  # read from the right
    ("a != b", Atom("≠", (A, B))), ("a >= b", Atom("≥", (A, B))),
    ("P(-a)", Atom("P", (Function("-", (A,)),))),
    ("$T", Atom("$true", ())), ("$F", Atom("$false", ())),
])
def test_what_only_prover9_writes_nominates_prover9(text, formula):
    assert detect_dialects(text)[0] == "prover9"
    result = api.parse_any(text)
    assert (result.dialect, result.formula) == ("prover9", formula)


@pytest.mark.parametrize("text, formula", [
    ("$true", Atom("$true", ())),
    ("$less(X, 1)", Atom("<", (X, Number(1)))),
])
def test_a_defined_word_nominates_tptp(text, formula):
    assert detect_dialects(text)[0] == "tptp_bare"
    result = api.parse_any(text)
    assert (result.dialect, result.formula) == ("tptp_bare", formula)


@pytest.mark.parametrize("text", [
    "x <-1", "x < -1", "P(-1)", "x - y = 2", "P(x - y)", "f(x) - g(y) = -3", "P(x -1)", "x = '$true'",
    "x = 'a != b'", "P(x)", "x - (y - 1) = 2",
])
def test_a_text_the_ladder_reads_is_read_by_the_ladder(text):
    result = api.parse_any(text)
    assert result.dialect == "fol"
    assert result.formula == MSFLParser().parse(text)


def test_a_connective_that_two_dialects_read_differently_is_no_signal():
    # a ≤ b in Prover9, b → a in TPTP: the text does not say which.
    assert detect_dialects("a <= b") == ("unicode",)
    assert not api.parse_any("a <= b").ok


# ---------------------------------------------------------------------------
# A rename hits whole names
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, repaired, names", [
    # The illegal name is the tail of a legal one: only the whole name 3 / 1 is renamed.
    ("∀x (3(x) → C3(x))", "∀x (P3(x) → C3(x))", (("3", "P3"),)),
    ("∀x (Q1(x) → 1(x))", "∀x (Q1(x) → P1(x))", (("1", "P1"),)),
    # A letter outside ASCII is a letter of the name.
    ("∀x (Ö1,2-diol(x) → ÖP12diol(x))", "∀x (P12diol(x) → ÖP12diol(x))", (("Ö1,2-diol", "P12diol"),)),
    ("∀x (Größe-A(x) → P(x))", "∀x (GreA(x) → P(x))", (("Größe-A", "GreA"),)),
    ("∀x (β-Ketose(x) → Ketose(x))", "∀x (Ketose2(x) → Ketose(x))", (("β-Ketose", "Ketose2"),)),
    ("∀x (H²O(x) → O(x))", "∀x (HO(x) → O(x))", (("H²O", "HO"),)),
    # One illegal name is the tail of another.
    ("∀x (3-oxo-steroid(x) → oxo-steroid(x))", "∀x (P3oxosteroid(x) → Oxosteroid(x))",
     (("3-oxo-steroid", "P3oxosteroid"), ("oxo-steroid", "Oxosteroid"))),
    # A parenthesised fragment in front belongs to the name.
    ("∀x ((2S)Flavan-4-one(x) → Flavan-4-one(x))", "∀x (P2SFlavan4one(x) → Flavan4one(x))",
     (("(2S)Flavan-4-one", "P2SFlavan4one"), ("Flavan-4-one", "Flavan4one"))),
])
def test_exactly_the_names_that_were_found_are_renamed(text, repaired, names):
    result = repair_formula(text)
    assert result.ok
    assert result.repaired_text == repaired
    assert result.names == names


def test_every_occurrence_is_renamed_and_a_quoted_one_is_not():
    result = repair_formula("∀x (1,2-diol(x) ∧ R('1,2-diol(x)') → 1,2-diol(x))")
    assert result.repaired_text == "∀x (P12diol(x) ∧ R('1,2-diol(x)') → P12diol(x))"


def test_a_token_of_an_earlier_formula_is_not_given_to_a_text_that_has_it():
    mapping = NameMapping()
    assert repair_formula("∀x 1,2-diol(x)", mapping=mapping).repaired_text == "∀x P12diol(x)"
    # Renaming here would write P12diol → P12diol, a tautology, for an implication between two
    # different predicates.
    second = repair_formula("∀x (1,2-diol(x) → P12diol(x))", mapping=mapping)
    assert not second.ok and second.issues[0].kind == "invalid_predicate_name"
    assert "two predicates" in second.issues[0].message
    # On its own mapping the text is repaired, with a token it does not use.
    assert repair_formula("∀x (1,2-diol(x) → P12diol(x))").repaired_text == "∀x (P12diol2(x) → P12diol(x))"


def test_the_lambda_binder_is_no_part_of_a_name():
    result = repair_formula("λx. 1,2-diol(x)")
    assert result.ok and result.names == (("1,2-diol", "P12diol"),)
