"""What APE says reaches the DRS and the formula whole: every argument, every symbol, every binding.

The DRS terms are what APE at the pinned commit prints for the sentence in the comment.
"""

import pytest

from unicode_logic_kit import MSFLParser, api
from unicode_logic_kit.ace import AceUnsupportedError, ace_drs_to_formula, map_ace_drs, parse_ape_drs
from unicode_logic_kit.ace._align import align_ape_tptp_formula
from unicode_logic_kit.ace.mapping import _kit_predicate, _named_constant, _predicate_names
from unicode_logic_kit.atp.z3_arith import is_valid_arith
from unicode_logic_kit.drt import drs_to_fol, parse_drs
from unicode_logic_kit.drt.nodes import Card, Eq, Pred, is_constant_name, is_predicate_name
from unicode_logic_kit.eval.equivalence import equivalent
from unicode_logic_kit.fol._msfl_nodes import free_variables
from unicode_logic_kit.fol.nodes import Atom, Constant, Not, Number, Quantifier, Variable
from unicode_logic_kit.fol.tptp_input import parse_tptp

parse = MSFLParser().parse


def _drs(text):
    return map_ace_drs(parse_ape_drs(text))


def _formula(text):
    return ace_drs_to_formula(parse_ape_drs(text)).formula


def _both_routes(text):
    return [drs_to_fol(_drs(text).drs), _formula(text)]


# --------------------------------------------------------------------------- #
# A measurement unit
# --------------------------------------------------------------------------- #

UNITS = [
    # John buys 3 kg of apples. / … 3 kg of water. / … 1 kg of apples.
    "drs([A,B],[object(A,apple,countable,kg,eq,3)-1/6,predicate(B,buy,named('John'),A)-1/2])",
    "drs([A,B],[object(A,water,mass,kg,eq,3)-1/6,predicate(B,buy,named('John'),A)-1/2])",
    "drs([A,B],[object(A,apple,countable,kg,eq,1)-1/6,predicate(B,buy,named('John'),A)-1/2])",
]


@pytest.mark.parametrize("text", UNITS)
def test_an_amount_is_not_read_as_a_number_of_things(text):
    mapping = _drs(text)
    assert not mapping.complete and [r.condition for r in mapping.unsupported] == [
        parse_ape_drs(text).conditions[0].render()]
    assert "unit kg" in mapping.unsupported[0].reason
    with pytest.raises(AceUnsupportedError, match="unit kg"):
        _formula(text)


def test_a_unit_inside_a_list_condition_is_refused_as_well():
    # At most 3 kg of apples wait.
    text = "drs([A,B],[[predicate(B,wait,A)-1/7,object(A,apple,countable,kg,leq,3)-1/6]])"
    with pytest.raises(AceUnsupportedError, match="unit kg"):
        _formula(text)
    # At most 3 apples wait: the same with the neutral value
    assert equivalent(_formula(text.replace("kg", "na")),
                      parse("∃≤3 x ∃e (Apple(x) ∧ Wait(e, x))"), method="solver").equivalent


# --------------------------------------------------------------------------- #
# The indefinite pronouns
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("pronoun", ["object(A,somebody,countable,na,eq,1)-1/2",    # Everybody waits.
                                     "object(A,something,dom,na,na,na)-1/2"])        # Everything waits.
def test_everybody_is_everyone_and_nobody_is_no_one(pronoun):
    every = f"drs([],[=>(drs([A],[{pronoun}]),drs([B],[predicate(B,wait,A)-1/3]))])"
    no = f"drs([],[=>(drs([A],[{pronoun}]),drs([],[-(drs([B],[predicate(B,wait,A)-1/3]))]))])"
    john_waits = parse("∃e Wait(e, john)")
    for formula in _both_routes(every):
        assert not any(isinstance(n, Atom) and n.predicate in ("Somebody", "Something")
                       for n in formula.walk())
        assert api.prove(john_waits, premises=[formula]).status == "proved"
    for formula in _both_routes(no):
        assert api.prove(Not(john_waits), premises=[formula]).status == "proved"
    assert _drs(every).drs == parse_drs("[ | [x1 | ] -> [e1 | Wait(e1, x1)]]")
    assert [r.target for r in _drs(every).rows][1] == "(none)"


def test_somebody_is_some_individual():
    # Somebody waits. / There is somebody.
    waits = "drs([A,B],[object(A,somebody,countable,na,eq,1)-1/1,predicate(B,wait,A)-1/2])"
    for formula in _both_routes(waits):
        assert equivalent(formula, parse("∃x ∃e Wait(e, x)"), method="solver").equivalent
    there_is = "drs([A],[object(A,somebody,countable,na,eq,1)-1/3])"
    for formula in _both_routes(there_is):
        assert api.prove(formula).status == "proved"          # a domain is never empty


# --------------------------------------------------------------------------- #
# One predicate name per symbol
# --------------------------------------------------------------------------- #

# There is a human X. X is not human.
HUMAN = ("drs([A],[object(A,human,countable,na,eq,1)-1/4,-(drs([B,C],"
         "[property(B,human,pos)-2/4,predicate(C,be,A,B)-2/2]))])")
HUMAN_TPTP = ("fof(f1, axiom, (? [A] : (human(A) & (~(? [B] : "
              "(property1(B,human,pos) & (A=B))))))).")


def test_a_noun_and_an_adjective_of_one_word_are_two_predicates():
    mapping = _drs(HUMAN)
    assert mapping.predicates == {("noun", "human", "pos"): "Human",
                                  ("adjective", "human", "pos"): "Human_adjective"}
    for formula in _both_routes(HUMAN):
        # consistent: it proves nothing about something else
        assert api.prove(Atom("Unrelated", ()), premises=[formula]).status == "refuted"
    theirs = align_ape_tptp_formula(parse_tptp(HUMAN_TPTP)[0].formula)
    assert equivalent(drs_to_fol(mapping.drs), theirs, method="solver").equivalent


def test_a_verb_and_a_noun_of_one_word_pass_the_arity_check():
    # John mans a dog. John is a man.
    text = ("drs([A,B,C,D],[object(A,dog,countable,na,eq,1)-1/4,predicate(B,man,named('John'),A)-1/2,"
            "object(C,man,countable,na,eq,1)-2/4,predicate(D,be,named('John'),C)-2/2])")
    for formula in _both_routes(text):
        assert api.check(formula).ok
        assert {a.predicate for a in formula.walk() if isinstance(a, Atom)} >= {"Man", "Man_verb"}


SYMBOLS = [("noun", "bond-to", "pos"), ("noun", "bond_to", "pos"), ("verb", "bond_to", "pos"),
           ("adjective", "tall", "comp_than"), ("adjective", "tall_comp_than", "pos"),
           ("noun", "human_adjective", "pos"), ("noun", "human", "pos"), ("adjective", "human", "pos"),
           ("verb", "part_of", "pos"), ("relation", "of", "pos"), ("preposition", "of", "pos"),
           ("noun", "café", "pos"), ("noun", "caf", "pos")]


def test_the_naming_is_injective_legal_and_blind_to_the_order():
    names = _predicate_names(SYMBOLS)
    assert set(names) == set(SYMBOLS) and len(set(names.values())) == len(SYMBOLS)
    assert all(is_predicate_name(name) for name in names.values())
    assert "Part_of" not in names.values()                   # the membership condition's
    assert _predicate_names(reversed(SYMBOLS)) == names
    # a word that shares its name with no other keeps the plain one
    assert _predicate_names([("adjective", "human", "pos")]) == {("adjective", "human", "pos"): "Human"}


@pytest.mark.parametrize("word", ["5-ring", "-", "", "человек", "Éclair", "_x", "3", "a b"])
def test_every_word_gets_a_legal_name(word):
    assert is_predicate_name(_kit_predicate(word))
    assert is_constant_name(_named_constant(word))


def test_a_word_that_starts_with_a_digit_reads_back_from_the_formula():
    # There is a five-ring X1.  (user lexicon: noun_sg('five-ring', '5-ring', neutr))
    text = "drs([A],[object(A,'5-ring',countable,na,eq,1)-1/4])"
    assert _drs(text).drs.conditions == (Pred("P5_ring", ("x1",)),)
    assert parse(_formula(text).to_unicode_str()) == _formula(text)


# --------------------------------------------------------------------------- #
# The noun whose symbol is na
# --------------------------------------------------------------------------- #

def test_the_noun_na_is_a_noun_and_a_coordination_has_none():
    # There are 3 sodiums.  (user lexicon: noun_pl(sodiums, na, neutr))
    sodium = _drs("drs([A],[object(A,na,countable,na,eq,3)-1/4])").drs
    assert sodium == parse_drs("[g1 | Card(g1, =, 3), [x1 | Part_of(x1, g1)] -> [ | Na(x1)]]")
    # Ann and Bea wait.
    group = _drs("drs([A,B],[has_part(B,named('Ann'))-1/'',predicate(A,wait,B)-1/4,"
                 "has_part(B,named('Bea'))-1/'',object(B,na,countable,na,eq,2)-1/''])").drs
    assert Card("g1", "=", 2) in group.conditions
    assert not any(isinstance(c, Pred) and c.name == "Na" for c in group.conditions)


# --------------------------------------------------------------------------- #
# Numbers
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("text", [
    # There is a number X. X < 30. X is 40.
    "drs([A,B],[object(A,number,countable,na,eq,1)-1/4,formula(A,<,int(30))-2/2,predicate(B,be,A,int(40))-3/2])",
    # There is a number X. X is 30. It is false that X = 30.
    "drs([A,B],[object(A,number,countable,na,eq,1)-1/4,predicate(B,be,A,int(30))-2/2,"
    "-(drs([],[formula(A,=,int(30))-3/6]))])",
    # There is a number X. X = 2. X is 2.5.
    "drs([A,B],[object(A,number,countable,na,eq,1)-1/4,formula(A,=,int(2))-2/2,predicate(B,be,A,real(2.5))-3/2])",
])
def test_a_number_is_one_numeral_in_every_position(text):
    formula = _formula(text)
    assert is_valid_arith(Not(formula))
    assert not any(isinstance(n, Constant) for n in formula.walk())


def test_a_number_participant_is_a_numeral_too():
    # John enters 3.
    assert _formula("drs([A],[predicate(A,enter,named('John'),int(3))-1/2])") == Quantifier(
        "∃", Variable("e1"), Atom("Enter", (Variable("e1"), Constant("john"), Number(3))))


@pytest.mark.parametrize("term, name", [
    ("int(30)", "c_30"), ("int(-5)", "c_m5"), ("real(1.5)", "c_1p5"), ("real(-0.5)", "c_m0p5"),
    ("real(1.0e-5)", "c_0p00001"), ("real(2.0)", "c_2"), ("real(1.0e22)", "c_1" + "0" * 22),
])
def test_the_constant_of_a_number_is_legal_and_one_per_value(term, name):
    # X is …
    mapping = _drs(f"drs([A,B],[object(A,number,countable,na,eq,1)-1/4,predicate(B,be,A,{term})-2/2])")
    assert mapping.drs.conditions[1] == Eq("x1", name)


def test_two_spellings_of_a_number_are_one_constant_and_a_string_is_another():
    mapping = _drs("drs([A,B,C,D],[object(A,number,countable,na,eq,1)-1/4,predicate(B,be,A,int(2))-2/2,"
                   "predicate(C,be,A,real(2.0))-3/2,predicate(D,be,A,string('2'))-4/2])")
    two, also_two, text = [c.b for c in mapping.drs.conditions[1:]]
    assert two == also_two == "c_2" and text != "c_2"


# --------------------------------------------------------------------------- #
# Bindings
# --------------------------------------------------------------------------- #

def test_a_referent_of_two_counting_lists_is_not_bound_twice():
    # Exactly 2 men X wait and exactly 3 dogs see X.
    text = ("drs([A,B,C,D],[[predicate(B,wait,A)-1/5,object(A,man,countable,na,exactly,2)-1/3],"
            "[predicate(D,see,C,A)-1/10,object(C,dog,countable,na,exactly,3)-1/9]])")
    with pytest.raises(AceUnsupportedError, match="shared|outside"):
        _formula(text)
    # Exactly 2 men wait and exactly 3 dogs bark: nothing shared
    apart = text.replace("see,C,A", "bark,C")
    assert equivalent(_formula(apart), parse(
        "∃=2 x ∃e (Man(x) ∧ Wait(e, x)) ∧ ∃=3 y ∃f (Dog(y) ∧ Bark(f, y))"), method="solver").equivalent


def test_a_referent_of_an_outer_box_may_occur_in_a_list():
    # If there is a man X then exactly 2 dogs see X.
    text = ("drs([],[=>(drs([A],[object(A,man,countable,na,eq,1)-1/5]),drs([B,C],"
            "[[predicate(C,see,B,A)-1/11,object(B,dog,countable,na,exactly,2)-1/10]]))])")
    assert equivalent(_formula(text), parse(
        "∀x (Man(x) → ∃=2 y ∃e (Dog(y) ∧ See(e, y, x)))"), method="solver").equivalent


# A man waits or he sleeps.
OR_HE = ("drs([],[v(drs([A,B],[object(A,man,countable,na,eq,1)-1/2,predicate(B,wait,A)-1/3]),"
         "drs([C],[predicate(C,sleep,A)-1/6]))])")


@pytest.mark.parametrize("text, meaning", [
    (OR_HE, "∃x (∃e (Man(x) ∧ Wait(e, x)) ∨ ∃f Sleep(f, x))"),
    # It is false that a man waits or that he sleeps.
    (OR_HE.replace("[v(", "[-(drs([],[v(").replace("]))])", "]))]))])"),
     "¬∃x (∃e (Man(x) ∧ Wait(e, x)) ∨ ∃f Sleep(f, x))"),
    # (A man waits or he sleeps) or he barks: the referent is moved out of both
    ("drs([],[v(drs([],[v(drs([A,B],[object(A,man,countable,na,eq,1)-1/2,predicate(B,wait,A)-1/3]),"
     "drs([C],[predicate(C,sleep,A)-1/6]))]),drs([D],[predicate(D,bark,A)-1/9]))])",
     "∃x ((∃e (Man(x) ∧ Wait(e, x)) ∨ ∃f Sleep(f, x)) ∨ ∃d Bark(d, x))"),
    # nothing shared: the disjuncts keep their own referents
    (OR_HE.replace("sleep,A", "sleep,named('Rex')"),
     "∃x ∃e (Man(x) ∧ Wait(e, x)) ∨ ∃f Sleep(f, rex)"),
])
def test_the_right_disjunct_sees_the_referents_of_the_left_one(text, meaning):
    for formula in _both_routes(text):
        assert not free_variables(formula)
        assert equivalent(formula, parse(meaning), method="solver").equivalent


def test_a_referent_no_box_declares_is_refused_on_both_routes():
    # no output of APE: B is used outside the negation that declares it
    text = "drs([A],[object(A,man,countable,na,eq,1)-1/2,-(drs([B],[predicate(B,wait,A)-1/3])),property(B,odd,pos)-1/4])"
    mapping = _drs(text)
    assert mapping.drs is None and mapping.unsupported
    with pytest.raises(AceUnsupportedError):
        _formula(text)


def test_only_a_wh_question_is_open_and_only_in_what_it_asks():
    # Who waits?
    result = ace_drs_to_formula(parse_ape_drs(
        "drs([],[question(drs([A,B],[query(A,who)-1/1,predicate(B,wait,A)-1/2]))])"))
    assert result.kind == "wh_question"
    assert {v.name for v in free_variables(result.formula)} == {name for name, _ in result.query_variables}
