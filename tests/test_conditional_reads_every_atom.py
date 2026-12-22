"""The sphere evaluator reads the whole formula before it evaluates any of it.

An atom is a proposition keyed by its text here, so an atom that is no free proposition (an
identity, a cardinality) and two different atoms with one text are refused by name, also where
the value of the formula is settled without them.
"""

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.modal_translation import standard_translation
from unicode_logic_kit.fol.nodes import And, Atom, Constant, Number, Or, Would
from unicode_logic_kit.semantics.conditional import (
    CounterfactualModel, cf_countermodel, cf_satisfies, might, would,
)

parse = MSFLParser(modal=True).parse

#: Two worlds, P and Q true at 0, Q alone at 1; the spheres of 0 are {0} and {0, 1}.
MODEL = CounterfactualModel((0, 1), {0: frozenset({"P", "Q"}), 1: frozenset({"Q"})},
                            {0: [frozenset({0}), frozenset({0, 1})]})

P, Q = Atom("P", ()), Atom("Q", ())
#: P of the numeral 1 and P of a constant named 1: two atoms, one text.
NUMERAL, NAMED = Atom("R", (Number(1),)), Atom("R", (Constant("1"),))
IDENTITY = Atom("=", (Constant("a"), Constant("b")))
COUNT = parse("|{x : S(x)}| ≥ 0")


@pytest.mark.parametrize("left, right", [(P, IDENTITY), (P, COUNT), (Or(P, NUMERAL), NAMED)],
                         ids=["identity", "cardinality", "one text"])
def test_an_atom_behind_a_settled_disjunct_is_read_and_refused(left, right):
    # P is true at world 0, so the disjunction is settled before its right side is reached
    with pytest.raises(NotImplementedError):
        cf_satisfies(Or(left, right), MODEL, 0)


@pytest.mark.parametrize("ask", [
    lambda: would(MODEL, 0, NUMERAL, NAMED), lambda: might(MODEL, 0, NUMERAL, NAMED),
    lambda: would(MODEL, 0, P, IDENTITY), lambda: cf_countermodel(Or(P, COUNT)),
    lambda: cf_countermodel(Would(NUMERAL, NAMED)),
], ids=["would", "might", "identity", "count", "search"])
def test_every_entry_point_refuses_the_same_atoms(ask):
    with pytest.raises(NotImplementedError):
        ask()


def test_the_conditionals_keep_their_values():
    # The innermost sphere of 0 with a P-world is {0}, and Q holds there. ¬P first holds in
    # {0, 1}, at 1 alone, where Q holds and P does not.
    assert would(MODEL, 0, P, Q) is True and might(MODEL, 0, P, Q) is True
    assert would(MODEL, 0, parse("¬P"), Q) is True
    assert would(MODEL, 0, parse("¬P"), P) is False and might(MODEL, 0, parse("¬P"), P) is False
    # No sphere has a world of P ∧ ¬P: every □→ from it is true and every ◇→ false.
    assert would(MODEL, 0, And(P, parse("¬P")), P) is True
    assert might(MODEL, 0, And(P, parse("¬P")), Q) is False
    # World 1 has the default sphere {1}.
    assert cf_satisfies(Would(Q, P), MODEL, 1) is False


@pytest.mark.parametrize("text", ["|{x : S(x)}| ≥ 0", "□(|{x : S(x)}| ≥ 1)"])
def test_the_standard_translation_makes_no_letter_of_a_cardinality(text):
    # ≥ with a world appended would be a ternary letter, and the valid |{x : S(x)}| ≥ 0 refuted
    with pytest.raises(NotImplementedError, match="cardinality"):
        standard_translation(parse(text))
