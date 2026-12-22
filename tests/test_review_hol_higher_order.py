r"""The second- and third-order writers: which symbol an occurrence is, and what a cardinality says.

An atom ``P(a)`` is a bound predicate inside ``∃P`` and a free one outside; a function at two arities is two
functions; an object variable ``P`` and a predicate ``P`` are two things. A writer that keeps one
entry per bare name writes another formula. The expected lines are the formula itself with each
symbol under a name of its own.
"""

import math
import operator
import re

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Function, Implies, Quantifier, SecondOrderQuantifier, Variable, Xor,
)
from unicode_logic_kit.hol import (
    HoAxiom, HoGoal, isabelle_ho_modal_theory, to_isabelle_fol, to_isabelle_free, to_thf_fol,
    to_thf_free,
)
from unicode_logic_kit.hol import lean
from unicode_logic_kit.hol.ho_modal import to_isabelle_ho_modal, to_thf_ho_modal
from unicode_logic_kit.hol.isabelle_modal import to_isabelle_modal
from unicode_logic_kit.hol.secondorder import to_isabelle_so, to_thf_so
from unicode_logic_kit.hol.thf_modal import to_thf_modal_full
from unicode_logic_kit.hol.thirdorder import to_isabelle_to, to_thf_to

SO = MSFLParser(second_order=True).parse
TO = MSFLParser(third_order=True).parse
MODAL = MSFLParser(third_order=True, modal=True).parse
ALICE, X = Constant("alice"), Variable("x")
FUN, NOT, AND, OR, IMP, ALL, EX = (rf"\<{name}>" for name in (
    "Rightarrow", "not", "and", "or", "longrightarrow", "forall", "exists"))


def statement(text):
    """What the goal line of an Isabelle theory or a THF problem states."""
    line = next(l for l in text.splitlines() if l.startswith(("lemma", "theorem", "thf(goal")))
    found = re.search(r'"(.*)"', line) or re.search(r"thf\(goal, conjecture, \( (.*) \)\)\.", line)
    return found.group(1)


# --------------------------------------------------------------------------- #
# Which symbol an occurrence is
# --------------------------------------------------------------------------- #

def test_a_minted_name_of_a_bound_predicate_captures_no_predicate_of_the_formula():
    # ∀P (P(alice) → Bound1(alice)) is false where Bound1 is empty. With the binder called Bound1
    # it would read ∀B (B(alice) → B(alice)), a tautology.
    source = "∀P (P(alice) → Bound1(alice))"
    assert statement(to_isabelle_to(TO(source))) == (
        f"({ALL}P::i {FUN} bool. ((P alice) {IMP} (Bound1 alice)))")
    assert statement(to_thf_to(TO(source))) == (
        "( ! [P_P: $i > $o] : ( ( P_P @ alice ) => ( bound1 @ alice ) ) )")
    for theory in (to_isabelle_ho_modal(MODAL(source)), to_thf_ho_modal(MODAL(source))):
        assert re.search(r"^consts Bound1 ::|type, \( bound1 :", theory, flags=re.M)


TWICE = {
    "function": And(Atom("P", (Function("f", (ALICE,)),)), Atom("P", (Function("f", (ALICE, ALICE)),))),
    "predicate": And(Atom("P", (ALICE,)), Atom("P", (ALICE, ALICE))),
}


@pytest.mark.parametrize("write, one, two", [
    (to_isabelle_so, 'consts f :: "i @ i"', 'consts f_2 :: "i @ i @ i"'),
    (to_isabelle_to, 'consts f :: "i @ i"', 'consts f_2 :: "i @ i @ i"'),
    (to_isabelle_ho_modal, 'consts f :: "i @ i"', 'consts f_2 :: "i @ i @ i"'),
    (to_thf_so, "( f : ( $i > $i ) )", "( f_2 : ( $i > $i > $i ) )"),
    (to_thf_to, "( f : $i > $i )", "( f_2 : $i > $i > $i )"),
    (to_thf_ho_modal, "( f : $i > $i )", "( f_2 : $i > $i > $i )"),
])
def test_a_function_at_two_arities_is_two_functions(write, one, two):
    text = write(TWICE["function"])
    assert one.replace("@", FUN) in text and two.replace("@", FUN) in text
    goal = statement(text).replace(" @ ", " ")
    assert re.search(r"\(\s*f alice\s*\)", goal) and re.search(r"\(\s*f_2 alice alice\s*\)", goal)


def test_a_predicate_at_two_arities_is_two_predicates():
    isabelle, thf = to_isabelle_so(TWICE["predicate"]), to_thf_so(TWICE["predicate"])
    assert f'consts p :: "i {FUN} bool"' in isabelle
    assert f'consts p_2 :: "i {FUN} i {FUN} bool"' in isabelle
    assert statement(isabelle) == f"((p alice) {AND} (p_2 alice alice))"
    assert "( p : ( $i > $o ) )" in thf and "( p_2 : ( $i > $i > $o ) )" in thf
    assert statement(thf) == "( ( p @ alice ) & ( p_2 @ alice @ alice ) )"


def test_a_predicate_can_be_free_in_one_place_and_bound_in_another():
    formula = SO("P(alice) → ∃P P(alice)")
    assert statement(to_isabelle_so(formula)) == (
        f"((p alice) {IMP} ({EX}P::i {FUN} bool. (P alice)))")
    assert statement(to_thf_so(formula)) == (
        "( ( p @ alice ) => ( ? [P: ( $i > $o )] : ( P @ alice ) ) )")


def test_a_bound_predicate_at_another_arity_is_refused_by_name():
    # ∃P has one arity, so P(alice, alice) under it is neither the bound predicate nor a free one
    with pytest.raises(NotImplementedError, match="P"):
        to_isabelle_so(SecondOrderQuantifier("∃", "P", 1, TWICE["predicate"]))


def test_a_predicate_spelled_like_a_bound_object_variable_is_no_variable():
    # ∀p P(p) with the predicate called p, too
    formula = Quantifier("∀", Variable("p"), Atom("p", (Variable("p"),)))
    assert statement(to_thf_to(formula)) == "( ! [P_V: $i] : ( p @ P_V ) )"
    assert "( p @ P_V )" in statement(to_thf_ho_modal(formula))


@pytest.mark.parametrize("write, declared", [
    (to_isabelle_so, 'consts c :: "i"'), (to_isabelle_to, 'consts c :: "i"'),
    (to_isabelle_ho_modal, 'consts c :: "i"'), (to_isabelle_fol, 'consts c :: "i"'),
    (to_isabelle_free, 'consts c :: "e"'), (to_isabelle_modal, 'consts c :: "e"'),
    (to_thf_so, "( c : $i )"), (to_thf_to, "( c : $i )"), (to_thf_ho_modal, "( c : $i )"),
    (to_thf_fol, "( c : $i )"), (to_thf_free, "( c : $i )"), (to_thf_modal_full, "( c : $i )"),
    (lean.to_lean_fol, "axiom c : Ind"),
])
def test_a_function_without_arguments_is_the_constant_of_its_name(write, declared):
    # c() and c are one symbol, so P(c()) → P(c) is a tautology on every route
    text = write(Implies(Atom("P", (Function("c", ()),)), Atom("P", (Constant("c"),))))
    assert text.count(declared) == 1
    assert "c_2" not in text


# --------------------------------------------------------------------------- #
# Binders, goals and declarations
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("write, universal", [
    (to_isabelle_fol, f"({ALL} x::i. (p x))"), (to_isabelle_so, f"({ALL}x::i. (p x))"),
    (to_isabelle_to, f"({ALL}x::i. (P x))"), (to_thf_to, "( ! [X_V: $i] : ( p @ X_V ) )"),
    (to_isabelle_ho_modal, r"mvalid (mall (\<lambda>x::i. (P x)))"),
    (to_thf_ho_modal, "mvalid @ ( ^ [W0: mu] : ( ! [X_V: $i] : ( ( p @ X_V ) @ W0 ) ) )"),
])
@pytest.mark.parametrize("spelling", ["∀", "forall"])
def test_both_spellings_of_the_universal_quantifier_are_universal(write, universal, spelling):
    assert universal in statement(write(Quantifier(spelling, X, Atom("P", (X,)))))


@pytest.mark.parametrize("write", [to_isabelle_to, to_thf_to, to_isabelle_ho_modal, to_thf_ho_modal,
                                   to_isabelle_modal, to_isabelle_so, to_isabelle_fol, to_thf_fol])
def test_a_quantifier_of_an_unknown_type_is_refused(write):
    with pytest.raises(ValueError):
        write(Quantifier("most", X, Atom("P", (X,))))


def test_a_binder_has_the_arity_the_whole_problem_gives_it():
    # the assumption applies G to two terms, so Pos is about binary relations, and so is ∃P Pos(P)
    assumption, goal = "Pos(G) ∧ G(alice, bob)", "∃P Pos(P)"
    thf = to_thf_to(TO(goal), [TO(assumption)])
    assert "( pos : ( $i > $i > $o ) > $o )" in thf
    assert statement(thf) == "( ? [P_P: $i > $i > $o] : ( pos @ P_P ) )"
    modal = to_thf_ho_modal(MODAL(goal), axioms=[HoAxiom("A1", MODAL(assumption))])
    assert "[P_P: $i > $i > mu > $o]" in statement(modal)


def test_two_goals_of_one_name_keep_their_own_formulas():
    goals = [HoGoal("g", Atom("P", ()), proof="oops"), HoGoal("g", Atom("Q", ()), proof="oops")]
    theory = isabelle_ho_modal_theory("T", [], goals)
    assert re.findall(r'^theorem g: "(.*)"', theory, flags=re.M) == ["mvalid P", "mvalid Q"]


@pytest.mark.parametrize("name", ["flt", "fgt", "fle", "fge"])
def test_a_predicate_named_like_an_ordering_is_declared(name):
    # In an axiom a name that no line declares is a variable: the axiom would speak of every predicate
    axiom = HoAxiom("A1", Atom(name, (ALICE,)))
    theory = isabelle_ho_modal_theory("T", [axiom], [HoGoal("g", Atom("Q", (ALICE,)), proof="oops")])
    assert f'consts {name} :: "i {FUN} sigma"' in theory
    assert f'axiomatization where A1: "mvalid ({name} alice)"' in theory


def test_exclusive_or_is_written_by_both_modal_writers():
    # P ⊕ Q is ¬(P ↔ Q)
    formula = Xor(Atom("P", (ALICE,)), Atom("Q", (ALICE,)))
    assert statement(to_isabelle_ho_modal(formula)) == "mvalid (mxor (P alice) (Q alice))"
    assert statement(to_thf_ho_modal(formula)) == (
        "mvalid @ ( mnot @ ( miff @ ( p @ alice ) @ ( q @ alice ) ) )")


# --------------------------------------------------------------------------- #
# Cardinalities
# --------------------------------------------------------------------------- #

COMPARE = {"=": operator.eq, "≠": operator.ne, "<": operator.lt, "≤": operator.le,
           ">": operator.gt, "≥": operator.ge}
SIZE = r"\{x::i\. \(p x\)\}"


def truth(lemma, size):
    """The truth value of a lemma about the set P when P has ``size`` elements (``inf``: infinitely many).

    HOL's ``card`` of an infinite set is 0; ``finite`` is what tells it from the empty set.
    """
    text = re.sub(rf"\(finite {SIZE}\)", str(size != math.inf), lemma)
    text = re.sub(rf"\(card {SIZE}\)", str(0 if size == math.inf else size), text)
    for symbol, word in ((NOT, " not "), (AND, " and "), (OR, " or "), (r"\<ge>", ">="),
                         (r"\<le>", "<="), (" = ", " == ")):
        text = text.replace(symbol, word)
    assert re.fullmatch(r"(?:[\d() <>=]|not|and|or|True|False)+", text), text
    return eval(text)                                                          # noqa: S307


@pytest.mark.parametrize("sign", sorted(COMPARE))
@pytest.mark.parametrize("bound", ["0", "1", "2", "2.5", "-1"])
def test_a_cardinality_counts_an_infinite_set_as_more_than_every_number(sign, bound):
    # |{x : P(x)}| is how many elements P has, in every structure, also in one with an infinite universe,
    # and a bound can be any number
    for source, holds in (
            (f"|{{x : P(x)}}| {sign} {bound}", lambda n: COMPARE[sign](n, float(bound))),
            (f"{bound} {sign} |{{x : P(x)}}|", lambda n: COMPARE[sign](float(bound), n))):
        lemma = statement(to_isabelle_so(SO(source)))
        for size in (0, 1, 2, 3, 4, math.inf):
            assert truth(lemma, size) == holds(size), (source, size, lemma)
        # what is written next to card is a natural number
        assert all(number.isdigit() for number in re.findall(r"\) (?:=|<|>|\\<\w+>) (\S+?)\)", lemma)), lemma


def test_two_cardinalities_are_compared_by_maps():
    # |P| = |Q| iff there is a bijection, |P| ≤ |Q| iff there is an injection of P into Q
    p, q = "{x::i. (p x)}", "{x::i. (q x)}"
    into = f"({EX}f::i {FUN} i. ((inj_on f {p}) {AND} ((f ` {p}) \\<subseteq> {q})))"
    assert statement(to_isabelle_so(SO("|{x : P(x)}| = |{x : Q(x)}|"))) == (
        f"({EX}f::i {FUN} i. (bij_betw f {p} {q}))")
    assert statement(to_isabelle_so(SO("|{x : P(x)}| ≤ |{x : Q(x)}|"))) == into
    # |Q| < |P| is the negation: P has no injection into Q
    assert statement(to_isabelle_so(SO("|{x : Q(x)}| < |{x : P(x)}|"))) == f"({NOT} {into})"


# --------------------------------------------------------------------------- #
# Identity in the second-order writers
# --------------------------------------------------------------------------- #

def test_the_second_order_writers_can_read_equality_as_identity():
    formula = And(Atom("=", (ALICE, ALICE)), Atom("≠", (ALICE, Constant("bob"))))
    assert statement(to_isabelle_so(formula, native_equality=True)) == (
        rf"((alice = alice) {AND} (alice \<noteq> bob))")
    assert statement(to_thf_so(formula, native_equality=True)) == (
        "( ( alice = alice ) & ( alice != bob ) )")
    # without the flag = stays the relation the theory declares
    assert f'consts feq :: "i {FUN} i {FUN} bool"' in to_isabelle_so(formula)


# --------------------------------------------------------------------------- #
# Lean
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("name", ["Example", "Export", "Repeat", "Theorem", "Where", "Fun"])
def test_a_keyword_of_lean_is_no_name(name):
    text = lean.to_lean_fol(Atom(name, (ALICE,)))
    word = name.lower()
    assert f"axiom {word}_2 :" in text and f"axiom {word} :" not in text


@pytest.mark.parametrize("name", ["Id", "Trivial", "Flip", "Measure"])
def test_the_axioms_of_a_lean_file_are_in_a_namespace_of_their_own(name):
    # id, trivial, flip and measure are declarations of Init; UFK.id is another name than id
    text = lean.to_lean_fol(Implies(Atom(name, (ALICE,)), Atom(name, (ALICE,))))
    lines = text.splitlines()
    first = next(i for i, line in enumerate(lines) if line.startswith("axiom"))
    assert "namespace UFK" in lines[:first]
    assert f"axiom {name.lower()} : " in text


def test_the_modal_lean_file_has_the_same_rules():
    text = lean.to_lean_modal_k(Implies(Atom("Example", ()), Atom("Id", ())))
    assert text.index("namespace UFK") < text.index("axiom")
    assert not re.search(r"^axiom example ", text, flags=re.M)
