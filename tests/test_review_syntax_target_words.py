"""A word written for a prover is the word of one symbol, at the number of arguments it has there."""

import pytest

from unicode_logic_kit.api import prove
from unicode_logic_kit.fol._fol_nodes import (
    constant_name_from_ascii, constant_name_to_ascii, numeral_key,
)
from unicode_logic_kit.fol._numeral_symbols import numeral_name
from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Count, Function, Iff, Implies, Measure, Not, Number, Quantifier,
    SortedConstant, SortedCount, Variable,
)
from unicode_logic_kit.fol.prover9_input import parse_prover9

X = Variable("x")
A, B, C = Constant("a"), Constant("b"), Constant("c")


# ---------------------------------------------------------------------------
# TPTP: a defined word has one arity
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("node, text", [
    # The words and arities of the TPTP language definition: $uminus is unary, the others binary.
    (Function("-", (A,)), "$uminus(a)"),
    (Function("-", (A, B)), "$difference(a,b)"),
    (Function("+", (A, B)), "$sum(a,b)"),
    (Function("*", (A, B)), "$product(a,b)"),
    (Function("/", (A, B)), "$quotient(a,b)"),
    (Atom("<", (A, B)), "$less(a,b)"),
    (Atom(">", (A, B)), "$greater(a,b)"),
    (Atom("≤", (A, B)), "$lesseq(a,b)"),
    (Atom("≥", (A, B)), "$greatereq(a,b)"),
    (Atom("=", (A, B)), "(a = b)"),
    (Atom("≠", (A, B)), "(a != b)"),
])
def test_a_symbol_is_written_as_the_word_of_its_arity(node, text):
    assert node.to_tptp() == text


@pytest.mark.parametrize("symbol, arity", [
    ("+", 1), ("*", 1), ("/", 1), ("+", 3), ("-", 3), ("*", 3), ("/", 3)])
def test_an_operator_at_an_arity_tptp_has_no_word_for_is_refused(symbol, arity):
    term = Function(symbol, (A, B, C)[:arity])
    with pytest.raises(NotImplementedError, match=f"applied to {arity} argument"):
        Atom("P", (term,)).to_tptp()


@pytest.mark.parametrize("symbol", list("=≠<>≤≥"))
@pytest.mark.parametrize("arity", [0, 1, 3])
def test_a_comparison_at_another_arity_is_refused(symbol, arity):
    with pytest.raises(NotImplementedError, match=f"applied to {arity} argument"):
        Not(Atom(symbol, (A, B, C)[:arity])).to_tptp()


def test_the_two_minus_signs_of_one_formula_are_two_words():
    node = Atom("=", (Function("-", (X,)), Function("-", (A, X))))
    assert Quantifier("∀", X, node).to_tptp() == "(![X]: ($uminus(X) = $difference(a,X)))"


def test_the_minus_a_prover9_file_brings_keeps_its_arity():
    assert parse_prover9("P(-(a))").to_tptp() == "p($uminus(a))"


# ---------------------------------------------------------------------------
# Prover9: two constants are two words
# ---------------------------------------------------------------------------

THETA = Constant("θ")                               # transliterated to theta


@pytest.mark.parametrize("one, other", [
    (THETA, Constant("theta")),
    (Constant("é"), Constant("u00e9")),
    (THETA, Function("theta", ())),                 # a function of no arguments is the constant
    (SortedConstant("θ", "S"), Constant("theta")),
])
@pytest.mark.parametrize("build", [
    lambda a, b: Implies(Atom("P", (a,)), Atom("P", (b,))),
    lambda a, b: Atom("R", (a, b)),
    lambda a, b: Quantifier("∀", X, Iff(Atom("R", (X, a)), Atom("R", (X, Function("f", (b,)))))),
    lambda a, b: Count("ge", Number(1), X, Atom("T", (X, a, b))),
    lambda a, b: Atom("R", (Function("f", (a, b)), X)),
])
def test_two_constants_of_one_spelling_are_refused(one, other, build):
    # P(θ) → P(theta) is not valid (the constants may denote two things); as one word it is.
    node = build(one, other)
    with pytest.raises(NotImplementedError, match="θ|é"):
        node.to_prover9()


def test_a_transliterated_constant_alone_is_written():
    assert And(Atom("P", (THETA,)), Atom("Q", (THETA, A))).to_prover9() == "(P(theta) & Q(theta, a))"
    assert Atom("P", (Function("f", (THETA,)),)).to_prover9() == "P(f(theta))"


def test_the_two_variables_of_an_atom_are_checked_without_a_connective_too():
    # x and X are both X in the text; R(x, X) must not be written as R(X, X).
    with pytest.raises(NotImplementedError, match="variable"):
        Atom("R", (X, Variable("X"))).to_prover9()


@pytest.mark.parametrize("node", [
    Atom("P", (Constant("1"),)), Atom("P", (Function("1", ()),)), Atom("1", ()),
    Not(Atom("=", (Constant("1"), Constant("2")))), Atom("P", (Constant("007"),)),
    Atom("P", (SortedConstant("12", "S"),)),
])
def test_a_name_of_digits_is_no_number(node):
    # Bare digits are a number to Mace4 (1 != 2 holds in every model there) and to the kit's reader.
    with pytest.raises(NotImplementedError, match="digits"):
        node.to_prover9()


def test_what_is_a_word_or_a_number_is_written_as_before():
    assert Atom("P", (Constant("2nd"), Number(1))).to_prover9() == 'P(2nd, "1")'
    assert Atom("P", (Constant("k2"),)).to_prover9() == "P(k2)"
    assert Measure(A, Constant("height")).to_prover9() == "measure(a, height)"
    assert parse_prover9('P(k2, "1")') == Atom("P", (Constant("k2"), Number(1)))


# ---------------------------------------------------------------------------
# The ASCII escape of a character
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("name, ascii_name", [
    ("é", "u00e9"), ("⊙", "u2299"), ("\uffee", "uffee"),
    ("\U00020000", "u00020000"), ("\U0001d6fc", "u0001d6fc"), ("\U0010fffd", "u0010fffd"),
])
def test_the_escape_of_a_character_reads_back(name, ascii_name):
    assert constant_name_to_ascii(name) == ascii_name
    assert constant_name_from_ascii(ascii_name) == name


def test_two_names_of_one_symbol_and_of_two_have_two_escapes():
    # U+20000 against U+2000 followed by the digit 0: u00020000 and u20000.
    assert constant_name_to_ascii("\U00020000") != constant_name_to_ascii("\u20000")
    assert constant_name_from_ascii("u20000") == "u20000"       # five digits: no escape of the kit


# ---------------------------------------------------------------------------
# A bool is no number
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("value", [True, False])
def test_a_bool_is_refused_when_the_number_is_built(value):
    with pytest.raises(ValueError, match="bool"):
        Number(value)
    with pytest.raises(ValueError, match="bool"):
        Count("ge", Number(value), X, Atom("P", (X,)))
    with pytest.raises(ValueError, match="bool"):
        SortedCount("ge", Number(value), X, "S", Atom("P", (X,)))
    with pytest.raises(ValueError, match="bool"):
        Number.from_dict({"_type": "Number", "value": value})
    with pytest.raises(NotImplementedError):
        numeral_name(value)


def test_the_numerals_are_what_they_were():
    assert Number(1) == Number(1.0) and numeral_key(Number(1).value) == numeral_name(1) == "1"
    assert prove(Atom("P", (Number(1),)), [Atom("P", (Number(1.0),))]).status == "proved"
    assert MSFLParser().parse("∃≥2 x P(x)").n == Number(2)
