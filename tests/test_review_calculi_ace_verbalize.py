"""The ACE text says what the DRS says: its scopes, all of its conditions, and its names.

The expected texts follow ACE's rules: ``and`` binds more strongly than ``or``, that more strongly than
``, and``, that more strongly than ``, or``; "it is false that" reaches the clauses that start with
``that``; an if-then takes in what follows it. The live tests send the same texts through APE.
"""

import pytest

from unicode_logic_kit.ace import ace_round_trip, ape_available, drs_to_ace, formula_to_ace
from unicode_logic_kit.ace import verbalize
from unicode_logic_kit.ace.verbalize import (
    AceVerbalizationError, modal_ace_round_trip, modal_formula_to_ace,
)
from unicode_logic_kit.drt import drs_to_fol, parse_drs
from unicode_logic_kit.fol.nodes import Atom, Box, Constant, Implies, Quantifier, Variable

live = pytest.mark.skipif(not ape_available(), reason="no APE binary reachable")

A, B, C, D = ("e1 | Wait(e1, ann)", "e2 | Wait(e2, bea)", "e3 | Wait(e3, cleo)", "e4 | Wait(e4, dan)")

SCOPES = [
    # ¬(A ∨ B)
    (f"[ | ~[ | [{A}] ∨ [{B}]]]", "It is false that Ann waits or that Bea waits."),
    # A ∧ (B ∨ C) → D
    (f"[ | [e1 | Wait(e1, ann), [{B}] ∨ [{C}]] -> [{D}]]",
     "If Ann waits, and Bea waits or Cleo waits then Dan waits."),
    # (A ∧ (B ∨ C)) ∨ D
    (f"[ | [e1 | Wait(e1, ann), [{B}] ∨ [{C}]] ∨ [{D}]]",
     "Ann waits, and Bea waits or Cleo waits, or Dan waits."),
    # A ∧ B ∨ C needs no comma
    ("[ | [e1, e2 | Wait(e1, ann), Wait(e2, bea)] ∨ [e3 | Wait(e3, cleo)]]",
     "Ann waits and Bea waits or Cleo waits."),
    # A → ((B → C) ∧ ¬D): the if-then goes last, or it would take in the negation
    (f"[ | [{A}] -> [ | [{B}] -> [{C}], ~[{D}]]]",
     "If Ann waits then it is false that Dan waits and if Bea waits then Cleo waits."),
    # ¬(A → B)
    (f"[ | ~[ | [{A}] -> [{B}]]]", "It is false that if Ann waits then Bea waits."),
    # ¬(A ∧ B) inside a conditional keeps its form, as a sentence of its own it is an if-then
    ("[ | [e3 | Wait(e3, cleo)] -> [ | ~[e1, e2 | Wait(e1, ann), Wait(e2, bea)]]]",
     "If Cleo waits then it is false that Ann waits and that Bea waits."),
    ("[ | ~[e1, e2 | Wait(e1, ann), Wait(e2, bea)]]",
     "If Ann waits then it is false that Bea waits."),
    # ¬(¬A ∧ ¬B): a negation takes in the next "that", so one of the two becomes the antecedent
    (f"[ | ~[ | ~[{A}], ~[{B}]]]",
     "If it is false that Ann waits then it is false that it is false that Bea waits."),
]


@pytest.mark.parametrize("box, text", SCOPES, ids=[t for _b, t in SCOPES])
def test_each_scope_is_written_with_the_words_that_carry_it(box, text):
    assert drs_to_ace(parse_drs(box)).text == text


@live
@pytest.mark.parametrize("box", [b for b, _t in SCOPES], ids=[t for _b, t in SCOPES])
def test_each_scope_comes_back_from_ape(box):
    trip = ace_round_trip(parse_drs(box))
    assert trip.equivalent, trip.detail


def test_two_clauses_that_would_take_in_each_other_are_refused():
    # A → ((A → B) ∧ (C → D)): whichever if-then comes first takes in the other
    box = (f"[ | [e5 | Wait(e5, eva)] -> [ | [{A}] -> [{B}], [{C}] -> [{D}]]]")
    with pytest.raises(AceVerbalizationError, match="take in"):
        drs_to_ace(parse_drs(box))
    # as sentences of their own they are no problem
    assert drs_to_ace(parse_drs(f"[ | [{A}] -> [{B}], [{C}] -> [{D}]]")).text == \
        "If Ann waits then Bea waits. If Cleo waits then Dan waits."


def _waits(event, name):
    return Quantifier("∃", Variable(event), Atom("Wait", (Variable(event), Constant(name))))


def _modal_with_a_disjunction():
    # A ∧ (B ∨ C) → □D
    from unicode_logic_kit.fol.nodes import And, Or
    antecedent = And(Atom("Wait", (Variable("e1"), Constant("ann"))), Or(_waits("e2", "bea"), _waits("e3", "cleo")))
    return Quantifier("∀", Variable("e1"), Implies(antecedent, Box(_waits("e4", "dan"))))


def test_the_modal_route_writes_scopes_the_same_way():
    assert modal_formula_to_ace(_modal_with_a_disjunction()).text == \
        "If Ann waits, and Bea waits or Cleo waits then Dan must wait."


@live
def test_the_modal_scope_comes_back_from_ape():
    trip = modal_ace_round_trip(_modal_with_a_disjunction())
    assert trip.equivalent, trip.detail


def test_a_conditional_without_referents_becomes_a_sentence():
    formula = Implies(Atom("Man", (Constant("john"),)), Atom("Mortal", (Constant("john"),)))
    assert formula_to_ace(formula).text == "If John is a man then John is a mortal."
    assert modal_formula_to_ace(Implies(formula.left, Box(_waits("e1", "john")))).text == \
        "If John is a man then John must wait."


# --------------------------------------------------------------------------- #
# Every condition
# --------------------------------------------------------------------------- #

GROUP = "g1, e1 | Card(g1, >=, 3), [x1 | Part_of(x1, g1)] -> [ | Man(x1)], Wait(e1, g1)"


@pytest.mark.parametrize("box, named", [
    # the text would only deny the sleeping, not the number or the membership
    (f"[{GROUP}, ~[e2 | Card(g1, =, 5), Sleep(e2, g1)]]", "Card"),
    (f"[{GROUP}, ~[e2 | Part_of(sue, g1), Bark(e2, rex)]]", "Part_of"),
    # x1 has no noun, so "of" has nothing to stand behind
    ("[x1, x2 | x1 = john, Of(x1, x2), Dog(x2)]", "Of"),
    # said of the group, where a noun speaks of its members
    (f"[{GROUP}, Large(g1)]", "Large"),
])
def test_a_condition_without_a_place_in_the_text_is_refused(box, named):
    with pytest.raises(AceVerbalizationError, match=named):
        drs_to_ace(parse_drs(box))


@pytest.mark.parametrize("box, text", [
    # a noun for a referent of an outer box
    ("[x1 | Man(x1), ~[e1 | Rich(x1), Wait(e1, x1)]]",
     "There is a man X1. If X1 waits then it is false that X1 is a rich."),
    ("[x1 | Man(x1), ~[ | Rich(x1)]]", "There is a man X1. It is false that X1 is a rich."),
    # the same condition twice
    ("[x1 | Man(x1), Man(x1)]", "There is a man X1. X1 is a man."),
])
def test_a_condition_on_an_outer_referent_is_said(box, text):
    assert drs_to_ace(parse_drs(box)).text == text


@live
@pytest.mark.parametrize("box", ["[x1 | Man(x1), ~[e1 | Rich(x1), Wait(e1, x1)]]",
                                 "[x1 | Man(x1), ~[ | Rich(x1)]]"])
def test_a_condition_on_an_outer_referent_comes_back(box):
    trip = ace_round_trip(parse_drs(box))
    assert trip.equivalent, trip.detail


# --------------------------------------------------------------------------- #
# Names
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("box", [
    "[x1, e1 | Man(x1), Be(e1, john, x1)]",                      # the copula: john = x1
    "[g1, e1 | Card(g1, =, 2), Part_of(john, g1), Part_of(mary, g1), Are(e1, g1, sue)]",
    "[e1 | Wait(e1, nobody)]", "[e1 | Wait(e1, everybody)]", "[e1 | See(e1, john, something)]",
    "[e1 | Wait(e1, he)]", "[ | Man(there)]",                    # He waits. / There is a man.
    "[x1, e1 | Somebody(x1), Wait(e1, x1)]",
    "[e1 | Wait(e1, john), Everything(e1)]",
    "[x1, e1 | Man(x1), See(e1, john, x1), Of(e1, mary)]",       # of Mary belongs to the man
    # one word as noun and as verb: the verb comes back as Man_verb
    "[x1, e1 | Man(x1), Man(e1, john, x1)]",
])
def test_a_name_that_would_come_back_as_something_else_is_refused(box):
    with pytest.raises(AceVerbalizationError):
        drs_to_ace(parse_drs(box))


SAFE_NAMES = [
    # a function word that is a content word when the lexicon says so, and digits that are no numeral
    ("[x1, x2, e1 | Man(x1), Dog(x2), Own(e1, x1, x2)]", "A man X1 owns a dog X2."),
    ("[x1 | Number(x1), x1 = c_007]", 'There is a number X1. X1 is "007".'),
    ("[x1 | Number(x1), x1 = c_7]", "There is a number X1. X1 is 7."),
    # the names of the mapping for a word in two parts of speech
    ("[x1 | Human(x1), ~[ | Human_adjective(x1)]]",
     "There is a human X1. It is false that X1 is a human-adjective."),
    # the noun whose symbol is na
    ("[g1, e1 | Card(g1, >=, 3), [x1 | Part_of(x1, g1)] -> [ | Na(x1)], Wait(e1, g1)]",
     "There are at least 3 nas X1. X1 wait."),
]


@pytest.mark.parametrize("box, text", SAFE_NAMES, ids=[t for _b, t in SAFE_NAMES])
def test_a_name_that_comes_back_is_used(box, text):
    assert drs_to_ace(parse_drs(box)).text == text


@live
@pytest.mark.parametrize("box", [b for b, _t in SAFE_NAMES], ids=[t for _b, t in SAFE_NAMES])
def test_a_name_that_is_used_comes_back(box):
    trip = ace_round_trip(parse_drs(box))
    assert trip.equivalent, trip.detail


# --------------------------------------------------------------------------- #
# The self-check
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("came_back, equivalent", [
    ("[x7, e7 | Man(x7), Wait(e7, x7)]", True),            # other bound names, the same statement
    ("[x1, e1 | Men(x1), Waits(e1, x1)]", False),          # similar names are other predicates
    ("[x1, e1 | Man(x1), Sleep(e1, x1)]", False),
])
def test_the_round_trip_compares_the_symbols_as_they_are(monkeypatch, came_back, equivalent):
    monkeypatch.setattr(verbalize, "ace_to_drs", lambda *args, **kwargs: parse_drs(came_back))
    trip = ace_round_trip(parse_drs("[x1, e1 | Man(x1), Wait(e1, x1)]"))
    assert trip.equivalent is equivalent and bool(trip.detail) is not equivalent


def test_the_modal_round_trip_compares_the_symbols_as_they_are(monkeypatch):
    from unicode_logic_kit.ace import translate
    from unicode_logic_kit.ace.translate import AceFormula
    must_wait = Box(_waits("e1", "john"))
    renamed = Box(Quantifier("∃", Variable("e1"), Atom("Waits", (Variable("e1"), Constant("john")))))
    for back, equivalent in ((must_wait, True), (renamed, False)):
        monkeypatch.setattr(translate, "ace_to_formula", lambda *args, _b=back, **kwargs: AceFormula(_b))
        assert modal_ace_round_trip(must_wait).equivalent is equivalent


@live
def test_the_drs_of_a_sentence_with_everybody_is_what_ape_means():
    from unicode_logic_kit import MSFLParser, api
    from unicode_logic_kit.ace import ace_to_drs
    john_waits = MSFLParser().parse("∃e Wait(e, john)")
    assert api.prove(john_waits, premises=[drs_to_fol(ace_to_drs("Everybody waits."))]).status == "proved"
    assert api.prove(john_waits, premises=[drs_to_fol(ace_to_drs("Every man waits."))]).status == "refuted"
