"""One description of what a node binds, read by every pass that follows names.

A node class says itself whether it is a term, which name it is an occurrence of and what it binds.
The scope passes of the parser, the free-variable computation, the substitution and the reduction of
sorts read that description, so a binder of any kind is treated like every other.
"""

import dataclasses

import pytest

from unicode_logic_kit import KripkeModel, satisfies_modal
from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.fol.naming import ParsingError
from unicode_logic_kit.fol.nodes import (
    NODE_CLASSES, And, Application, Atom, Cardinality, Constant, Count, Diamond, Down, Implies,
    Knows, Lambda, LambdaVar, Nominal, Not, Number, PredicateTerm, Quantifier, SecondOrderQuantifier,
    SortedCardinality, SortedConstant, SortedCount, SortedQuantifier, Variable, beta_reduce,
    free_variables, substitute, to_fol,
)
from unicode_logic_kit.fol._msfl_nodes import lower_counting
from unicode_logic_kit.fol.qml import qml_is_valid
from unicode_logic_kit.semantics.secondorder import satisfies_so
from unicode_logic_kit.semantics.tarski import Structure

FOL = MSFLParser()
MODAL = MSFLParser(modal=True)
SO = MSFLParser(second_order=True)
SOM = MSFLParser(second_order=True, modal=True)

X, Y = Variable("x"), Variable("y")


# ---------------------------------------------------------------------------
# The description itself
# ---------------------------------------------------------------------------

def test_every_class_with_a_bound_name_says_so():
    # The field that holds a bound name is called ``variable``, ``param`` or, for a predicate
    # quantifier, ``predicate`` next to a scope. A class with one of them that declares nothing would
    # be walked through as if it bound nothing.
    for name, cls in NODE_CLASSES.items():
        fields = {f.name for f in dataclasses.fields(cls)}
        binds = bool(fields & {"variable", "param"}) or {"predicate", "formula"} <= fields
        assert (cls._BINDS is not None) == binds, name


def test_the_terms_are_the_classes_that_denote_an_element_or_a_property():
    assert {name for name, cls in NODE_CLASSES.items() if cls._IS_TERM} == {
        "Variable", "Constant", "SortedConstant", "Number", "Function", "LambdaVar", "Measure",
        "Cardinality", "SortedCardinality", "PredicateTerm"}


@pytest.mark.parametrize("node, kinds", [
    # |{x:S : P(x)}| ≥ 2 : the atom ≥ and the matrix P(x); the cardinality is a term.
    (Atom("≥", (SortedCardinality(X, "S", Atom("P", (X,))), Number(2))), ["Atom", "Atom"]),
    (Atom("≥", (Cardinality(X, Atom("P", (X,))), Number(2))), ["Atom", "Atom"]),
    # Positive(G): one atom; the property in argument position is a term.
    (Atom("Positive", (PredicateTerm("G"),)), ["Atom"]),
])
def test_subformulas_leave_out_every_term(node, kinds):
    assert [type(n).__name__ for n in node.subformulas()] == kinds


# ---------------------------------------------------------------------------
# An agent bound by a binder of object variables is a variable
# ---------------------------------------------------------------------------

_SORTED_MODAL = MSFLParser(modal=True, many_sorted=True)


@pytest.mark.parametrize("parser, text", [
    (MODAL, "∀x K_x P"), (MODAL, "∃x B_x P"),
    (MODAL, "∃≥1 x K_x P"), (MODAL, "∃≤2 x Say_x P"), (MODAL, "∃=3 x Want_x P"),
    (MODAL, "|{x : K_x P}| > 1"),
    (_SORTED_MODAL, "∀x:S K_x P"), (_SORTED_MODAL, "∃≥2 x:S K_x P"),
])
def test_the_agent_of_a_bound_name_is_the_bound_variable(parser, text):
    node = parser.parse(text)
    agents = [n.agent for n in node.walk() if hasattr(n, "agent")]
    assert agents == [Variable("x")]
    assert parser.parse(node.to_unicode_str()) == node


def test_a_group_member_bound_by_a_counting_quantifier_is_the_bound_variable():
    group = MODAL.parse("∃≥2 x E_{x,b} P").formula.group
    assert group == (Variable("x"), Constant("b"))


def test_some_x_and_at_least_one_x_are_the_same_question():
    # "At least one x with φ" is "some x with φ", so the equivalence is valid whatever φ is.
    assert qml_is_valid(MODAL.parse("∃≥1 x K_x P(x) ↔ ∃x K_x P(x)"))


def test_a_name_no_object_binder_binds_is_the_named_agent():
    # ↓x binds a world, not an individual, so K_x under it speaks about the agent named x.
    assert MODAL.parse("↓x.K_x P").formula.agent == Constant("x")


# ---------------------------------------------------------------------------
# The innermost binder of a name wins, whatever kind it is
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("parser, text, inner", [
    (FOL, "λx. ∀x P(x)", Atom("P", (X,))),
    (FOL, "λx. ∃≥2 x P(x)", Atom("P", (X,))),
    (SO, "λP. ∀P P(x)", Atom("P", (X,))),
    (SO, "λP. ∃P ¬P", Not(Atom("P", ()))),
    (MODAL, "λi. ↓i.◇i", Diamond(Nominal("i"))),
])
def test_an_inner_binder_shadows_the_parameter(parser, text, inner):
    assert parser.parse(text).body.formula == inner


def test_the_reduct_does_not_depend_on_the_spelling_of_a_bound_predicate():
    # (λP. (P ∧ ∃P ¬P))(Q) is Q ∧ ∃R ¬R: the second P is the quantifier's own.
    reduced = beta_reduce(SO.parse("(λP. (P ∧ ∃P ¬P))(Q)"))
    assert reduced == SO.parse("Q ∧ ∃P ¬P")
    # In a structure where Q is true, some proposition is false, so the conjunction is true.
    assert satisfies_so(reduced, Structure(domain=[0], predicates={("Q", 0): {()}}))


# ---------------------------------------------------------------------------
# A parameter binds its name in every position of the body
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("parser, redex, reduct", [
    (FOL, "(λx. P(x))(bob)", "P(bob)"),
    (FOL, "(λfoo. P(foo))(bob)", "P(bob)"),
    (FOL, "(λfoo. P(foo(a), foo))(bob)", "P(bob(a), bob)"),
    (MODAL, "(λalice. K_alice P(alice))(bob)", "K_bob P(bob)"),
    (MODAL, "(λalice. E_{alice, carl} P)(bob)", "E_{bob, carl} P"),
    (MODAL, "(λi. ◇i)(Q)", "◇Q"),
    (MODAL, "(λworld. ◇world)(Q)", "◇Q"),
    (MODAL, "(λi. ◇i)(j)", "◇j"),
    (MODAL, "(λi. (i ∧ P(i)))(home)", "home ∧ P(home)"),
    (MODAL, "◇((λi. i)(j))", "◇j"),             # the redex itself stands where a formula has to
    (MODAL, "□P ∧ ((λi. i)(j))", "□P ∧ j"),
])
def test_beta_replaces_every_occurrence_of_the_parameter(parser, redex, reduct):
    result = beta_reduce(parser.parse(redex))
    assert result.to_unicode_str() == parser.parse(reduct).to_unicode_str()
    if "(a)" not in reduct:         # bob(a) is an application of the constant, not a Function node
        assert result == parser.parse(reduct)


def test_a_quoted_constant_is_never_the_parameter():
    node = FOL.parse("λfoo. P('foo', foo)")
    assert node == Lambda(LambdaVar("foo"), Atom("P", (Constant("foo"), LambdaVar("foo"))))
    # The marker of the quotes does not leave the parser.
    assert all(type(n) in (Lambda, LambdaVar, Atom, Constant) for n in node.walk())
    assert beta_reduce(Application(node, Constant("bob"))) == FOL.parse("P(foo, bob)")
    # 'x' is the constant x under λx as well.
    assert FOL.parse("λx. P('x')").body == Atom("P", (Constant("x"),))
    sorted_node = MSFLParser(many_sorted=True).parse("λfoo. P('foo':S)")
    assert sorted_node.body == Atom("P", (SortedConstant("foo", "S"),))
    assert type(sorted_node.body.args[0]) is SortedConstant


@pytest.mark.parametrize("parser, text", [
    (MODAL, "λi. @i P"),
    (MSFLParser(dependence=True), "λx. ∃y/{x} R(x, y)"),
    (MSFLParser(many_sorted=True), "λfoo. P(foo:S, foo(x))"),
])
def test_a_parameter_in_a_place_for_a_plain_name_is_refused_by_name(parser, text):
    with pytest.raises(ParsingError, match="lambda parameter"):
        parser.parse(text)


# ---------------------------------------------------------------------------
# A substitution captures no free name, whatever kind of name it is
# ---------------------------------------------------------------------------

def test_a_free_predicate_is_not_captured_by_a_predicate_quantifier():
    # (λQ. ∀P (P → Q))(P): the argument is the free proposition P. ∀R (R → P) is false where P is
    # false (take R true); the captured ∀P (P → P) would be true everywhere.
    reduced = beta_reduce(SO.parse("(λQ. ∀P (P → Q))(P)"))
    assert reduced.predicate != "P"
    assert reduced.formula == Implies(Atom(reduced.predicate, ()), Atom("P", ()))
    assert not satisfies_so(reduced, Structure(domain=[0], predicates={("P", 0): set()}))
    assert SO.parse(reduced.to_unicode_str()) == reduced


def test_the_bound_predicate_is_renamed_where_it_stands_as_an_argument_too():
    third = MSFLParser(third_order=True)
    reduced = beta_reduce(third.parse("(λQ. ∀P (Pos(P) → (P(a) ∧ Q)))(P(b))"))
    bound = reduced.predicate
    assert bound != "P"
    assert reduced.formula == Implies(
        Atom("Pos", (PredicateTerm(bound),)),
        And(Atom(bound, (Variable("a"),)), Atom("P", (Variable("b"),))))


def test_a_free_nominal_is_not_captured_by_the_down_arrow():
    # (λP. ↓x.□P)(@x Q) at world 0, where 0 sees 1, x names 2 and Q holds at 0 only:
    # ↓y.□@x Q asks for Q at the world named x, which is 2, so it is false. Captured, @x would
    # go to world 0 itself, where Q is true.
    reduced = beta_reduce(MODAL.parse("(λP. ↓x.□P)(@x Q)"))
    model = KripkeModel(worlds={0, 1, 2}, relations={"alethic": {(0, 1)}},
                        valuation={0: {"Q"}, 1: set(), 2: set()}, nominals={"x": 2})
    assert reduced.variable != Nominal("x")
    assert satisfies_modal(reduced, model, 0) is False
    assert MODAL.parse(reduced.to_unicode_str()) == reduced


@pytest.mark.parametrize("parser, redex", [
    (MODAL, "(λP. ∀a P)(K_a Q)"),               # the agent a of the argument, under ∀a
    (MODAL, "(λP. ∃≥2 a P)(E_{a, b} Q)"),
    (MODAL, "(λP. λa. P)(K_a Q)"),
    (FOL, "(λQ. λP. (P ∧ Q))(P)"),              # a predicate under λP
    (FOL, "(λQ. λf. Q)(R(f(x)))"),              # a function under λf
    (FOL, "(λx. λfoo. R(x, foo))(foo)"),        # a constant under λfoo
    (MODAL, "(λP. λi. (i ∧ P))(◇i)"),           # a nominal under λi
    (SO, "(λQ. ∃P (P ∧ Q))(P)"),
])
def test_the_text_of_a_reduct_reads_back_as_the_reduct(parser, redex):
    reduced = beta_reduce(parser.parse(redex))
    assert parser.parse(reduced.to_unicode_str()) == reduced


def test_a_constant_that_becomes_an_agent_is_not_bound_by_the_text():
    # ∀b K_a P(b) with a := the constant b. As an agent the constant has no quoted form, so the
    # quantifier over b is renamed.
    node = Quantifier("∀", Variable("b"), Knows(Variable("a"), Atom("P", (Variable("b"),))))
    result = substitute(node, Variable("a"), Constant("b"))
    assert result == Quantifier("∀", Variable("b0"), Knows(Constant("b"), Atom("P", (Variable("b0"),))))
    # In term position the constant is quoted and nothing is renamed.
    plain = substitute(Quantifier("∀", X, Atom("R", (X, Y))), Y, Constant("x"))
    assert plain == Quantifier("∀", X, Atom("R", (X, Constant("x"))))


def test_a_substitution_stops_at_a_binder_of_its_target():
    node = And(Atom("P", (X,)), Count("ge", Number(1), X, Atom("P", (X,))))
    assert substitute(node, X, Constant("c")) == And(
        Atom("P", (Constant("c"),)), Count("ge", Number(1), X, Atom("P", (X,))))
    down = Down(Nominal("i"), Nominal("i"))
    assert substitute(down, Nominal("i"), Nominal("j")) == down


def test_free_variables_of_every_binder():
    matrix = Atom("R", (X, Y))
    for node in (Quantifier("∀", X, matrix), SortedQuantifier("∀", X, "S", matrix),
                 Count("ge", Number(1), X, matrix), SortedCount("ge", Number(1), X, "S", matrix),
                 Cardinality(X, matrix), SortedCardinality(X, "S", matrix)):
        assert free_variables(node) == {Y}
    assert free_variables(SecondOrderQuantifier("∀", "R", 2, matrix)) == {X, Y}
    assert free_variables(Down(Nominal("x"), Knows(X, matrix))) == {X, Y}


# ---------------------------------------------------------------------------
# The guard of a sort is not bound by a predicate quantifier
# ---------------------------------------------------------------------------

_SO_SORTED = MSFLParser(second_order=True, many_sorted=True)


@pytest.mark.parametrize("matrix, reduced", [
    ("∀x:S Q(x)", "∀x (S(x) → Q(x))"),
    ("∃x:S Q(x)", "∃x (S(x) ∧ Q(x))"),
])
def test_the_guard_stays_the_sort(matrix, reduced):
    # ∀S (S(alice) → ∀x:S Q(x)): the quantifier binds a predicate that is called S, the matrix
    # speaks about the sort S. Renaming the bound predicate changes nothing about the formula.
    clash = to_fol(_SO_SORTED.parse(f"∀S (S(alice:T) → {matrix})"))
    fresh = clash.predicate
    assert fresh != "S"
    assert clash == SO.parse(f"∀{fresh} ({fresh}(alice) → {reduced})")


def test_the_reduced_formula_has_the_truth_value_of_the_sorted_one():
    # Sort S = {0}, Q = {0}, alice = 0. Every x of the sort S is in Q, so the consequent is true and
    # the sentence is true. Captured, the bound S = {0, 1} holds of alice and 1 is not in Q: false.
    structure = Structure(domain=[0, 1], constants={"alice": 0},
                          predicates={("Q", 1): {(0,)}, ("S", 1): {(0,)}, ("T", 1): {(0, )}})
    formula = _SO_SORTED.parse("∀S (S(alice:T) → ∀x:S Q(x))")
    assert satisfies_so(to_fol(formula), structure) is True


def test_a_counting_quantifier_over_a_sort_keeps_its_guard_too():
    # ∀S ∃≥1 x:S Q(x): lower_counting writes the same guard S(x).
    formula = SecondOrderQuantifier(
        "∀", "S", 1, SortedCount("ge", Number(1), X, "S", Atom("Q", (X,))))
    for lowered in (lower_counting(formula), to_fol(formula)):
        assert lowered.predicate != "S"
        assert {a.predicate for a in lowered.atoms()} == {"S", "Q"}


def test_a_predicate_quantifier_without_such_a_sort_is_left_alone():
    formula = _SO_SORTED.parse("(∀S S(alice:T)) ∧ ∀x:S Q(x)")
    assert to_fol(formula) == SO.parse("(∀S S(alice)) ∧ ∀x (S(x) → Q(x))")
