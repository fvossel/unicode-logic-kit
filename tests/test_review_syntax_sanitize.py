"""sanitize_names renames the symbols of a formula and nothing else, at every place that holds one."""

import pytest

from unicode_logic_kit.api import prove
from unicode_logic_kit.drt import parse_drs
from unicode_logic_kit.fol._msfl_nodes import free_symbols
from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Function, Implies, Knows, Lambda, LambdaVar, Nominal, Not, PredicateTerm,
    Quantifier, SecondOrderQuantifier, SlashedExists, SortedConstant, SortedQuantifier, Variable,
)
from unicode_logic_kit.fol.sanitize import NameMapping, sanitize_all, sanitize_names

FOL = MSFLParser()
SO = MSFLParser(second_order=True)
SORTED = MSFLParser(many_sorted=True)

X, Y1 = Variable("x"), Variable("y_1")
FOO = Constant("foo")
TRUE, FALSE = Atom("$true", ()), Atom("$false", ())


# ---------------------------------------------------------------------------
# A constant of the logic is no symbol
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("node", [TRUE, FALSE, Atom("⊤", ()), Atom("⊥", ())])
def test_the_truth_constants_are_kept(node):
    sanitized, mapping = sanitize_names(node)
    assert sanitized == node
    assert mapping.predicate == {} and mapping.used == set()


def test_falsity_still_implies_everything():
    # ⊥ → P is valid. As a letter, False → P is not (False true, P false).
    formula = Implies(FALSE, Atom("p_1", ()))
    sanitized, _ = sanitize_names(formula)
    assert sanitized == Implies(FALSE, Atom("P1", ()))
    assert prove(sanitized).status == "proved"


def test_a_user_predicate_spelled_like_a_truth_constant_is_renamed():
    # With an argument, $true is an ordinary predicate of an odd name.
    sanitized, _ = sanitize_names(Atom("$true", (FOO,)))
    assert sanitized == Atom("True", (FOO,))


# ---------------------------------------------------------------------------
# Every place that holds the name of a symbol is renamed with it
# ---------------------------------------------------------------------------

P1X = Atom("P_1", (X,))

# (parser of the mode, formula with illegal names, the same formula with the legal ones). The
# expected node is written down by hand: one token per symbol, wherever the symbol stands.
PLACES = [
    # the binder of a predicate and its occurrences
    (SO, SecondOrderQuantifier("∀", "P_1", 1, Implies(Atom("P_1", (FOO,)), Atom("P_1", (FOO,)))),
     SecondOrderQuantifier("∀", "P1", 1, Implies(Atom("P1", (FOO,)), Atom("P1", (FOO,))))),
    # a predicate as an argument and as a head
    (MSFLParser(third_order=True), And(Atom("Pos", (PredicateTerm("G_1"),)), Atom("G_1", (FOO,))),
     And(Atom("Pos", (PredicateTerm("G1"),)), Atom("G1", (FOO,)))),
    # the slash set names the variable the outer quantifier binds
    (MSFLParser(dependence=True),
     Quantifier("∀", Y1, SlashedExists(X, ("y_1",), Atom("P", (X, Y1)))),
     Quantifier("∀", Variable("v0"), SlashedExists(X, ("v0",), Atom("P", (X, Variable("v0")))))),
    # a sort is the unary predicate of its name; a sorted constant is the constant of its name
    (SORTED, SortedQuantifier("∀", X, "my_sort", Atom("my_sort", (SortedConstant("a", "my_sort"),))),
     SortedQuantifier("∀", X, "Mysort", Atom("Mysort", (SortedConstant("c_a", "Mysort"),)))),
    # an agent is the constant of its name
    (MSFLParser(modal=True), Knows(Constant("Bob-1"), Atom("P", (Constant("Bob-1"),))),
     Knows(Constant("c_Bob1"), Atom("P", (Constant("c_Bob1"),)))),
    # a lambda parameter and its occurrences
    (FOL, Lambda(LambdaVar("par am"), Atom("P", (LambdaVar("par am"),))),
     Lambda(LambdaVar("v0"), Atom("P", (LambdaVar("v0"),)))),
]


@pytest.mark.parametrize("parser, node, expected", PLACES)
def test_a_symbol_has_one_token_wherever_it_stands(parser, node, expected):
    sanitized, mapping = sanitize_names(node)
    assert sanitized == expected
    assert parser.parse(sanitized.to_unicode_str()) == sanitized
    # nothing came loose from its binder and nothing was bound that was free
    assert len(free_symbols(sanitized)) == len(free_symbols(node))
    assert set(mapping.reverse().values()) >= {name for _, name in free_symbols(node)}


@pytest.mark.parametrize("formula, status", [
    # The sort Car and the predicate car are two symbols: with Car = {0} and car = {} the sentence
    # is false. Renaming car to Car would make it "every Car is a Car".
    (SortedQuantifier("∀", X, "Car", Atom("car", (X,))), "refuted"),
    # c:S and c are one constant, so P(a) → P(a:S) is P(a) → P(a).
    (Implies(Atom("P", (Constant("a"),)), Atom("P", (SortedConstant("a", "S"),))), "proved"),
    # λ-free first-order input with a parameter-like clash: P_1 and P1 are two predicates.
    (Implies(Quantifier("∃", X, P1X), Quantifier("∃", X, Atom("P1", (X,)))), "refuted"),
])
def test_the_verdict_does_not_change(formula, status):
    assert prove(formula).status == status
    assert prove(sanitize_names(formula)[0]).status == status


# ---------------------------------------------------------------------------
# The alphabet of a token is [A-Za-z0-9]
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("node, expected", [
    (Atom("H²O", ()), "HO"),                    # ² is a digit to str.isdigit, not to the grammar
    (Atom("P٣", (FOO,)), "P(foo)"),             # ٣ (Arabic-Indic three)
    (Atom("P", (Function("f²x", (FOO,)),)), "P(fx(foo))"),
    (Atom("P", (Constant("m²"),)), "P(c_m)"),
    (Atom("P", (Constant("CO₂"),)), "P(c_CO)"),
    (Atom("²", ()), "P"),
    (Atom("P", (Constant("²"),)), "P(c_0)"),
])
def test_a_digit_is_an_ascii_digit(node, expected):
    sanitized, _ = sanitize_names(node)
    assert sanitized.to_unicode_str() == expected
    assert FOL.parse(expected) == sanitized


def test_a_quoted_constant_of_a_drs_with_a_subscript_is_read():
    # The box parser takes the token of a quoted constant from the same mapping.
    drs = parse_drs('[x | Molecule(x), x = "CO₂"]')
    assert "c_CO" in str(drs) and "CO₂" not in str(drs)


# ---------------------------------------------------------------------------
# A legal name keeps its token
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text", [
    "P(foo, foo(bar)) ∧ Q(c_k2)",               # a constant and a function of one name; the c_ form
    "P(f(x), g1(c_1))",
    "∀x (Human(x) → Mortal(x)) ∧ Loves(alice, bob)",
    "λfoo. P(foo, foo(x))",
])
def test_a_formula_with_legal_names_is_unchanged(text):
    node = FOL.parse(text)
    assert sanitize_names(node)[0] == node


@pytest.mark.parametrize("order", [1, -1])
def test_a_legal_name_keeps_its_token_whatever_comes_first(order):
    illegal, legal = Atom("Foo_Bar", ()), Atom("FooBar", ())
    parts = [illegal, legal][::order]
    assert sanitize_names(And(*parts))[0] == And(*[
        legal if part is legal else Atom("FooBar2", ()) for part in parts])
    assert sanitize_all(parts)[0] == [
        legal if part is legal else Atom("FooBar2", ()) for part in parts]


def test_sanitizing_twice_changes_nothing():
    node = And(Atom("p_1", (Constant("a"), Function("G-1", (Variable("x_1"),)))), Not(Atom("P1", ())))
    once = sanitize_names(node)[0]
    assert sanitize_names(once)[0] == once


def test_a_later_call_keeps_the_tokens_of_an_earlier_one():
    mapping = NameMapping()
    assert sanitize_names(Atom("Foo_Bar", ()), mapping)[0] == Atom("FooBar", ())
    # FooBar already stands for Foo_Bar in this problem, so the legal name has to give way.
    assert sanitize_names(Atom("FooBar", ()), mapping)[0] == Atom("FooBar2", ())
    assert mapping.reverse() == {"FooBar": "Foo_Bar", "FooBar2": "FooBar"}


def test_a_replacement_avoids_the_names_of_every_class():
    # P1 is the lambda parameter; the free predicate P_1 must not become P1 under it.
    node = Lambda(LambdaVar("P1"), And(LambdaVar("P1"), Atom("P_1", ())))
    assert sanitize_names(node)[0] == Lambda(LambdaVar("P1"), And(LambdaVar("P1"), Atom("P12", ())))


def test_a_nominal_is_renamed_with_its_occurrences():
    parser = MSFLParser(modal=True)
    node = And(Nominal("world one"), parser.parse("@i P"))
    sanitized = sanitize_names(node)[0]
    assert sanitized == And(Nominal("c_worldone"), parser.parse("@i P"))
    assert parser.parse(sanitized.to_unicode_str()) == sanitized
