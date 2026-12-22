"""The vocabulary of a formula: which names it uses, wherever they stand and whoever binds them."""

import pytest

from unicode_logic_kit.api import prove
from unicode_logic_kit.fol._atom_keys import atom_key
from unicode_logic_kit.fol._free_parameters import parameterize
from unicode_logic_kit.fol._symbol_names import SymbolNames
from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Application, Atom, Constant, Function, Implies, Knows, Lambda, LambdaVar, PredicateTerm,
    SecondOrderQuantifier, SortedConstant, Variable,
)
from unicode_logic_kit.fol.signature import (
    ConstantDecl, FunctionDecl, PredicateDecl, Signature, inventory_of,
)
from unicode_logic_kit.fol.qml import to_thf_modal
from unicode_logic_kit.hol.isabelle_modal import to_isabelle_modal
from unicode_logic_kit.semantics.truthtable import is_tautology

FOL = MSFLParser()
SO = MSFLParser(second_order=True)
MODAL = MSFLParser(modal=True)
TO = MSFLParser(third_order=True)
TEAM = MSFLParser(dependence=True)

X = Variable("x")
FOO, FOO_CALL = Constant("foo"), Function("foo", ())


# ---------------------------------------------------------------------------
# A function of no arguments is the constant of its name
# ---------------------------------------------------------------------------

SAME = Implies(Atom("P", (FOO,)), Atom("P", (FOO_CALL,)))       # P(foo) → P(foo)


def test_the_two_spellings_have_one_key():
    assert atom_key(SAME.left) == atom_key(SAME.right) == "P(foo)"
    # a constant that is written in quotes: the call is that constant too
    assert atom_key(Atom("P", (Function("k2", ()),))) == atom_key(Atom("P", (Constant("k2"),))) == "P(k2)"
    assert is_tautology(SAME)


@pytest.mark.parametrize("writer", [to_thf_modal, to_isabelle_modal])
def test_a_writer_declares_one_symbol(writer):
    text = writer(SAME)
    assert "foo_2" not in text
    # The text of the pair is the text of the formula with the constant twice, up to parentheses.
    plain = writer(Implies(SAME.left, SAME.left))
    assert text.replace("( foo )", "foo").replace("(foo)", "foo") == plain


def test_the_symbol_table_has_one_name_for_both():
    names = SymbolNames(SAME, lambda name: name)
    assert names.const == {"foo": "foo"} and names.func == {}
    assert names.function(FOO_CALL) == names.constant("foo") == "foo"


@pytest.mark.parametrize("backend", ["z3", "cvc5"])
def test_the_solvers_prove_it(backend):
    if backend == "cvc5":
        pytest.importorskip("cvc5")
    assert prove(SAME, backends=[backend]).status == "proved"


@pytest.mark.parametrize("constant", [Constant("x"), SortedConstant("x", "S"), Function("x", ())])
def test_a_free_variable_named_like_the_constant_is_refused_in_every_spelling(constant):
    with pytest.raises(NotImplementedError, match="'x'"):
        parameterize([Atom("R", (X, constant))], after_variables=True)


@pytest.mark.parametrize("formula", [SAME, And(SAME.left, SAME.right)])
def test_the_signature_declares_one_constant(formula):
    signature = Signature.from_formulas([formula])
    assert dict(signature.constants) == {"foo": ConstantDecl("foo", None)}
    assert dict(signature.functions) == {}
    assert signature.validate(formula) == []
    assert inventory_of(formula) == ({("P", 1)}, set(), {"foo"})


def test_a_constant_and_a_function_with_arguments_still_clash():
    with pytest.raises(ValueError, match="both as a constant and as a function"):
        Signature.from_formulas([Atom("P", (FOO_CALL,)), Atom("P", (Function("foo", (X,)),))])


# ---------------------------------------------------------------------------
# A term counts wherever it stands
# ---------------------------------------------------------------------------

BOB = SortedConstant("bob", "Human")

# (formula, its constants with their sorts, its predicates with their arities), read off by hand.
TERMS = [
    (MODAL.parse("K_alice Rain"), {"alice": None}, {"Rain": 1 - 1}),
    (Knows(BOB, Atom("Rain", ())), {"bob": "Human"}, {"Rain": 0}),
    (MODAL.parse("C_{alice,bob} Rain"), {"alice": None, "bob": None}, {"Rain": 0}),
    (TEAM.parse("∀x =(bob, x)"), {"bob": None}, {}),
    (Application(Lambda(LambdaVar("x"), Atom("P", (LambdaVar("x"),))), Constant("alice")),
     {"alice": None}, {"P": 1}),
    (FOL.parse("|{x : Likes(x, eve)}| ≥ 2"), {"eve": None}, {"Likes": 2}),
]


@pytest.mark.parametrize("formula, constants, predicates", TERMS)
def test_from_formulas_and_the_inventory_find_every_term(formula, constants, predicates):
    signature = Signature.from_formulas([formula])
    assert {name: d.sort for name, d in signature.constants.items()} == constants
    assert {name: d.arity for name, d in signature.predicates.items()} == predicates
    assert signature.sorts == {sort for sort in constants.values() if sort}
    assert inventory_of(formula) == (set(predicates.items()), set(), set(constants))


@pytest.mark.parametrize("formula, constants, predicates", TERMS)
def test_validate_checks_every_term(formula, constants, predicates):
    declared = {name: PredicateDecl(name, arity) for name, arity in predicates.items()}
    messages = Signature(predicates=declared).validate(formula)
    assert messages == [f"undeclared constant '{name}'" for name in constants]
    assert Signature.from_formulas([formula]).validate(formula) == []


def test_the_sort_of_an_agent_is_compared_with_its_declaration():
    signature = Signature(predicates={"Rain": PredicateDecl("Rain", 0)},
                          constants={"bob": ConstantDecl("bob", "Robot")}, sorts={"Robot"})
    assert signature.validate(Knows(BOB, Atom("Rain", ()))) == [
        "constant 'bob' is annotated sort 'Human' here but declared sort 'Robot' in the signature"]


# ---------------------------------------------------------------------------
# A bound name is no vocabulary
# ---------------------------------------------------------------------------

ALICE = Signature(constants={"alice": ConstantDecl("alice", None)})


@pytest.mark.parametrize("text", [
    "∀P (P(alice) → P(alice))",
    "(∀P P(alice)) ∧ (∃P P(alice, alice))",         # two variables, each of its own arity
    "∀P ∃Q (P(alice) ↔ Q(alice, alice))",
    "∀P (P(alice) ∧ ∃P P(alice, alice))",           # the inner binder shadows the outer one
])
def test_a_bound_predicate_needs_no_declaration(text):
    formula = SO.parse(text)
    signature = Signature.from_formulas([formula])
    assert dict(signature.predicates) == {} and set(signature.constants) == {"alice"}
    assert ALICE.validate(formula) == []
    assert inventory_of(formula) == (set(), set(), {"alice"})


def test_the_free_occurrence_of_a_bound_name_is_vocabulary():
    # The second P is outside the scope of ∀P. The declared P has arity 2, the bound one arity 1.
    formula = SO.parse("(∀P P(alice)) ∧ P(alice, alice)")
    assert dict(Signature.from_formulas([formula]).predicates) == {"P": PredicateDecl("P", 2)}
    assert ALICE.validate(formula) == ["undeclared predicate 'P' (arity 2)"]
    assert inventory_of(formula)[0] == {("P", 2)}


def test_the_sort_of_a_declared_predicate_is_not_asked_of_a_variable_of_its_name():
    signature = Signature(predicates={"P": PredicateDecl("P", 1, ("Robot",))},
                          constants={"bob": ConstantDecl("bob", "Human")}, sorts={"Robot", "Human"})
    assert signature.validate(SO.parse("∀P P(bob)")) == []
    assert signature.validate(SO.parse("P(bob)")) == [
        "predicate 'P' argument 1 expects sort 'Robot', got sort 'Human'"]


@pytest.mark.parametrize("text, arities, missing", [
    ("Pos(G)", {"Pos": 1, "G": 1}, "G"),            # no evidence: a property of arity 1
    # Pos holds the binary R, so what stands beside it in the slot is binary too.
    ("Pos(G) ∧ Pos(R) ∧ R(alice, alice)", {"Pos": 1, "G": 2, "R": 2}, "G"),
])
def test_a_predicate_in_argument_position_is_vocabulary(text, arities, missing):
    formula = TO.parse(text)
    signature = Signature.from_formulas(iter([formula]))        # any iterable, read once
    assert {name: d.arity for name, d in signature.predicates.items()} == arities
    assert signature.validate(formula) == []
    without = Signature(predicates={n: d for n, d in signature.predicates.items() if n != missing},
                        constants=signature.constants)
    assert without.validate(formula) == [f"undeclared predicate '{missing}' (in argument position)"]
    assert ALICE.validate(TO.parse("∀G Pos(G)")) == ["undeclared predicate 'Pos' (arity 1)"]


def test_the_messages_are_in_the_order_of_the_text():
    messages = Signature().validate(MODAL.parse("K_alice Likes(father(bob), carol)"))
    assert messages == [
        "undeclared constant 'alice'", "undeclared predicate 'Likes' (arity 2)",
        "undeclared function 'father' (arity 1)", "undeclared constant 'bob'",
        "undeclared constant 'carol'"]


# ---------------------------------------------------------------------------
# The dict of a signature
# ---------------------------------------------------------------------------

def test_the_dict_gives_back_a_signature_whose_sorts_are_all_listed():
    closed = Signature(predicates={"P": PredicateDecl("P", 1, ("Human",))},
                       functions={"f": FunctionDecl("f", 1, None, "Robot")},
                       sorts={"Human", "Robot"})
    assert Signature.from_dict(closed.to_dict()) == closed
    # The constructor takes the sorts as given; the dict form adds the ones the declarations mention.
    bare = Signature(predicates={"P": PredicateDecl("P", 1, ("Human",))})
    assert bare.sorts == frozenset()
    assert Signature.from_dict(bare.to_dict()).sorts == {"Human"}


def test_a_hand_built_binder_is_read_like_a_parsed_one():
    node = SecondOrderQuantifier("∀", "G", 1, Atom("Pos", (PredicateTerm("G"),)))
    assert dict(Signature.from_formulas([node]).predicates) == {"Pos": PredicateDecl("Pos", 1)}
