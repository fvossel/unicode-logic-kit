"""Names and numbers reach a solver unchanged in meaning: its keywords, minted unknowns, thresholds."""

from decimal import Decimal
from fractions import Fraction

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.atp.z3_fuzzy import fuzzy_get_model, fuzzy_is_satisfiable, fuzzy_is_valid
from unicode_logic_kit.atp.z3_input import parse_smtlib, to_smtlib
from unicode_logic_kit.fol.nodes import (
    Atom, Constant, Function, LukNegation, SecondOrderQuantifier, StrongConjunction, WeakConjunction,
)

A, P, Q = Constant("alice"), Atom("P", []), Atom("Q", [])

#: What Z3's SMT-LIB reader looks for behind an opening parenthesis (smt2parser), and the words of the
#: standard's grammar.
READER_WORDS = ("let ! as _ forall exists lambda choice match case par root-obj pattern no-pattern named weight qid "
                "skid ex-act lblneg lblpos lbl not is assert declare-fun define-fun BINARY DECIMAL HEXADECIMAL "
                "NUMERAL STRING").split()

#: Names of Z3's own that Z3 5 does not let a text declare again over the same argument sorts.
BUILTIN_NAMES = ("case-def char.is_digit char.to_int equals equiv iff linear-order partial-order "
                 "piecewise-linear-order tree-order set.intersect").split()


@pytest.mark.parametrize("word", READER_WORDS)
def test_a_symbol_named_like_a_word_of_the_reader_reads_back(word):
    def read_back(formula):
        [back] = parse_smtlib(to_smtlib(formula))
        return back

    [term] = read_back(Atom("P", [Function(word, [A])])).args
    assert isinstance(term, Function) and term.args == (A,)
    assert read_back(Atom(word, [A])).args == (A,)
    # Renamed or not, one symbol: the word occurs twice and both occurrences are the same function.
    first, second = read_back(Atom("R", [Function(word, [A]), Function(word, [Constant("bob")])])).args
    assert first.name == second.name and (first.args, second.args) == ((A,), (Constant("bob"),))


@pytest.mark.parametrize("name", BUILTIN_NAMES)
def test_a_symbol_named_like_one_of_z3s_own_reads_back(name):
    bob = Constant("bob")
    for args in ((A,), (A, bob), (A, bob, A)):
        [back] = parse_smtlib(to_smtlib(Atom("P", [Function(name, list(args))])))
        assert isinstance(back.args[0], Function) and back.args[0].args == args
        [back] = parse_smtlib(to_smtlib(Atom(name, list(args))))
        assert back.args == args
    [back] = parse_smtlib(to_smtlib(Atom("P", [Constant(name)])))
    assert isinstance(back.args[0], Constant)


def test_a_threshold_is_not_moved():
    contradiction = StrongConjunction(P, LukNegation(P))        # max(0, p + (1-p) - 1) = 0 for every p
    middle = WeakConjunction(P, LukNegation(P))                 # min(p, 1-p), at most 1/2
    for threshold in (1e-10, 1e-300, Fraction(1, 10**12), Decimal("1e-20")):
        assert not fuzzy_is_satisfiable(contradiction, threshold)
        assert fuzzy_get_model(contradiction, threshold) is None
    assert fuzzy_is_satisfiable(contradiction, 0)
    for threshold in (0.5000000001, Fraction(1, 2) + Fraction(1, 10**12)):
        assert not fuzzy_is_satisfiable(middle, threshold)
    assert fuzzy_is_satisfiable(middle, 0.5) and not fuzzy_is_satisfiable(middle, 0.5, strict=True)
    assert fuzzy_is_satisfiable(middle, 0.4999999999, strict=True)


def test_a_float_threshold_is_the_decimal_it_is_written_as():
    # The degree of the formula below is min(p, 1 - 9p/1, ...): with q = 1-p repeated nine times,
    # min(p, max(0, 1 - 9p)) is at most 1/10, reached at p = 1/10. The float 0.1 stores a little more than 1/10.
    nine = LukNegation(P)
    for _ in range(8):
        nine = StrongConjunction(nine, LukNegation(P))          # max(0, 1 - 9p)
    assert fuzzy_is_satisfiable(WeakConjunction(P, nine), 0.1)
    assert not fuzzy_is_satisfiable(WeakConjunction(P, nine), 0.1, strict=True)


@pytest.mark.parametrize("name", ["Rain", "sup!0", "inf!0", "other!0", "bound!0!!P(alice)", "result", "edge!R!0!0",
                                  "?sup!0", "atom!0!Q"])
def test_the_name_of_a_letter_does_not_matter(name):
    letter = Atom(name, [])
    some = SecondOrderQuantifier("∃", "P", 1, Atom("P", [A]))     # degree 1
    every = SecondOrderQuantifier("∀", "P", 1, Atom("P", [A]))    # degree 0
    assert fuzzy_is_satisfiable(WeakConjunction(some, LukNegation(letter)))           # the letter at 0
    assert fuzzy_is_satisfiable(WeakConjunction(LukNegation(every), letter))          # the letter at 1
    assert not fuzzy_is_satisfiable(WeakConjunction(every, letter), 0.5)              # at most 0
    assert not fuzzy_is_valid(WeakConjunction(some, letter))
