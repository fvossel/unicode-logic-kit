"""Names in a DRS keep what they stand for: read from text, resolved, translated back, and validated."""

import pytest

from unicode_logic_kit import api
from unicode_logic_kit.drt import DRS, FolToDrsError, drs_to_fol, fol_to_drs, parse_drs
from unicode_logic_kit.drt.nodes import Card, Impl, Neg, Or, Part, Pred
from unicode_logic_kit.drt.parser import DRSSyntaxError
from unicode_logic_kit.drt.resolve import resolve_anaphora
from unicode_logic_kit.fol.nodes import And, Atom, Constant, Count, Implies, Not, Number, Quantifier, Variable
from unicode_logic_kit.fol.tptp_input import parse_tptp


# --------------------------------------------------------------------------- #
# A quoted constant and a bare one
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("quoted, bare", [
    ('"John Doe"', "c_JohnDoe"), ('"x"', "c_x"), ('"a-b"', "c_ab"),
])
@pytest.mark.parametrize("quoted_first", [True, False])
def test_a_quoted_constant_gets_a_name_no_bare_constant_of_the_text_has(quoted, bare, quoted_first):
    # two different individuals, one tall and one not: satisfiable, so it proves nothing else
    first, second = (quoted, bare) if quoted_first else (bare, quoted)
    drs = parse_drs(f"[ | Tall({first}), ~[ | Tall({second})]]")
    positive, negative = drs.conditions
    assert positive.args != negative.drs.conditions[0].args
    assert bare in (positive.args + negative.drs.conditions[0].args)       # the bare one keeps its name
    assert api.prove(Atom("Unrelated", ()), premises=[drs_to_fol(drs)]).status == "refuted"


def test_every_bare_constant_is_reserved_and_one_name_stays_one_constant():
    drs = parse_drs('[ | P("a b"), P("a-b"), P(c_ab), P(c_ab2), P("a b")]')
    names = [c.args[0] for c in drs.conditions]
    assert names[2:4] == ["c_ab", "c_ab2"] and names[0] == names[4]
    assert len(set(names)) == 4
    # quotes around a legal name are only a way to write it
    same = parse_drs('[ | P("john"), Q(john)]')
    assert same.conditions == (Pred("P", ("john",)), Pred("Q", ("john",)))


# --------------------------------------------------------------------------- #
# Digits
# --------------------------------------------------------------------------- #

# str.isdigit holds for each of them: superscripts, a subscript, a circled digit (int() refuses
# these four), and the digit three of four other scripts (int() reads those as 3)
@pytest.mark.parametrize("digit", list("²³₃③٣३๓３"))
@pytest.mark.parametrize("box", ["[g | Card(g, >=, {})]", "[g | Card(g, >=, 1{})]", "[g | Card(g, =, {}2)]"])
def test_a_number_is_written_with_the_ten_ascii_digits(digit, box):
    assert digit.isdigit()
    with pytest.raises(DRSSyntaxError):
        parse_drs(box.format(digit))
    assert parse_drs("[g | Card(g, >=, 13)]").conditions == (Card("g", ">=", 13),)


# --------------------------------------------------------------------------- #
# Pronouns
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("strict", [True, False])
def test_two_pronouns_are_no_antecedents_of_each_other(strict):
    drs = parse_drs("[u, v | PRONOUN(u), PRONOUN(v), Beats(u, v)]")
    with pytest.raises(ValueError, match="no accessible referent"):
        resolve_anaphora(drs, strict=strict)


def test_each_pronoun_ends_at_a_referent_that_is_none():
    # a farmer x owns a donkey y; he beats it. The most recent referent that is no pronoun is y for both.
    drs = parse_drs("[x, y, u, v | Farmer(x), Donkey(y), Owns(x, y), PRONOUN(u), PRONOUN(v), Beats(u, v)]")
    report = resolve_anaphora(drs, strict=False)
    assert [(r.referent, r.antecedent, r.candidates) for r in report.resolutions] == \
        [("u", "y", ("y", "x")), ("v", "y", ("y", "x"))]
    # someone of the two does the beating: Beats(u, v) with u, v ∈ {x, y}
    claim = Quantifier("∃", Variable("x"), And(
        Atom("Donkey", (Variable("x"),)), Atom("Beats", (Variable("x"), Variable("x")))))
    assert api.prove(claim, premises=[drs_to_fol(report.drs)]).status == "proved"


def test_a_pronoun_left_for_later_is_no_antecedent_either():
    drs = parse_drs("[x, u, v | Man(x), PRONOUN(u), PRONOUN(v), Sees(u, v)]")
    report = resolve_anaphora(drs, pronouns=["u"])
    assert [(r.antecedent, r.ambiguous) for r in report.resolutions] == [("x", False)]


# --------------------------------------------------------------------------- #
# From a formula back to a DRS
# --------------------------------------------------------------------------- #

V, A = Variable("v"), Variable("a")


def _exists(variable, body):
    return Quantifier("∃", variable, body)


@pytest.mark.parametrize("formula", [
    # ∃a (P(a) ∧ ¬P('a')): true with P = {1}, 'a' = 0. With the constant read as the variable it is ⊥.
    _exists(A, And(Atom("P", (A,)), Not(Atom("P", (Constant("a"),))))),
    Atom("P", (Constant("x1"),)),
    Atom("=", (Constant("john"), Constant("z"))),
    # a free variable named john would become the constant
    Atom("P", (Variable("john"),)),
    # ∃v ∃≥2 v Part_of(v, v) counts the parts of themselves, not the parts of the outer v
    _exists(V, Count("ge", Number(2), V, Atom("Part_of", (V, V)))),
])
def test_a_term_whose_name_would_mean_something_else_in_a_drs_is_refused(formula):
    with pytest.raises(FolToDrsError):
        fol_to_drs(formula)


def test_a_tptp_constant_of_one_letter_is_refused_on_the_translation_edge():
    formula = parse_tptp("fof(f, axiom, ?[A]: (p(A) & ~p(a))).")[0].formula
    with pytest.raises(FolToDrsError, match="spelled like a referent"):
        api.translate(formula, "fol", "drs")


@pytest.mark.parametrize("box", [
    "[ | [ | Man(john)] -> [ | Mortal(john)]]",
    "[ | [ | Man(john)] -> [x | Dog(x), Own(john, x)]]",
    "[x | Man(x), [ | Rich(x)] -> [ | Happy(x)]]",
    "[ | ~[ | [ | Man(john)] -> [ | Mortal(john)]]]",
    "[ | [ | P(john)] -> [ | [ | Q(john)] -> [ | R(john)]]]",
    # the shape with a ∀, for comparison
    "[ | [x | Man(x)] -> [ | Mortal(x)]]",
])
def test_the_inverse_takes_a_conditional_without_referents(box):
    formula = drs_to_fol(parse_drs(box))
    assert fol_to_drs(formula) == parse_drs(box)
    assert drs_to_fol(fol_to_drs(formula)) == formula


def test_a_modal_conditional_without_referents_is_rebuilt_too():
    from unicode_logic_kit.ace.reverse_modal import ModalImpl, fol_to_modal_drs
    from unicode_logic_kit.fol.nodes import Box
    wait = Quantifier("∃", Variable("e1"), Atom("Wait", (Variable("e1"), Constant("john"))))
    shell = fol_to_modal_drs(Implies(Atom("Man", (Constant("john"),)), Box(wait)))
    assert shell == ModalImpl(parse_drs("[ | Man(john)]"), "must", parse_drs("[e1 | Wait(e1, john)]"))


# --------------------------------------------------------------------------- #
# Validation
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("build", [
    lambda box: DRS((), (Impl(box, box),)),
    lambda box: DRS((), (Or(box, box),)),
    lambda box: DRS((), (Neg(box), Neg(box))),
], ids=["impl", "or", "two negations"])
def test_equal_trees_get_equal_verdicts(build):
    shared = DRS(("x",), (Pred("P", ("x",)),))
    one = build(shared)
    read_back = parse_drs(one.to_box_notation())          # equal, with a box object per place
    assert one == read_back
    for tree in (one, read_back):
        with pytest.raises(ValueError, match="more than one box"):
            tree.validate()


def test_a_shared_box_without_referents_is_no_clash():
    shared = DRS((), (Part("john", "g"),))
    assert DRS(("g",), (Neg(shared), Neg(shared))).validate() is True
