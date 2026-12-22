"""The text of a name: the whole term, escaped for its target, and never bound by accident.

``to_unicode_str`` promises a text that reads back as the node, or a refusal. ``to_latex`` promises
LaTeX. Both write names at many places (constants, predicates, functions, sorts, agents, nominals),
and one kind of name is spelled, escaped and read by one rule at all of them.
"""

import pytest

from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, At, Atom, Believes, CommonKnowledge, Constant, Diamond, DistributedKnowledge, Down,
    EverybodyKnows, Function, Knows, Lambda, LambdaVar, Nominal, PredicateTerm, Quantifier, Says,
    SecondOrderQuantifier, SortedConstant, SortedQuantifier, Variable, Wants, beta_reduce,
)
from unicode_logic_kit.fol._msfl_nodes import key_text

FOL = MSFLParser()
MODAL = MSFLParser(modal=True)
SORTED_MODAL = MSFLParser(modal=True, many_sorted=True)

X = Variable("x")
P, Q = Atom("P", ()), Atom("Q", ())


# ---------------------------------------------------------------------------
# An agent term is written whole
# ---------------------------------------------------------------------------

FATHER_OF_ALICE = Function("father", (Constant("alice"),))
FATHER_OF_BOB = Function("father", (Constant("bob"),))


@pytest.mark.parametrize("build", [
    lambda a: Knows(a, P), lambda a: Believes(a, P), lambda a: Says(a, P), lambda a: Wants(a, P),
    lambda a: EverybodyKnows((a, Constant("c")), P), lambda a: DistributedKnowledge((a,), P),
    lambda a: CommonKnowledge((Constant("c"), a), P),
])
@pytest.mark.parametrize("render", [
    lambda n: n.to_unicode_str(), lambda n: n.to_latex(), lambda n: n.tree_str(), lambda n: n.to_dot(),
])
def test_two_compound_agents_have_two_texts(build, render):
    one, other = render(build(FATHER_OF_ALICE)), render(build(FATHER_OF_BOB))
    assert "alice" in one and "bob" in other


def test_the_text_of_a_compound_agent_is_no_other_formula():
    # The grammar has no compound agent, so the text is refused and not read as the agent 'father'.
    node = beta_reduce(MODAL.parse("(λx. K_x P)(father(alice))"))
    assert node == Knows(FATHER_OF_ALICE, P)
    assert node.to_unicode_str() == "K_{father(alice)} P"
    assert node.to_latex() == "K_{father(alice)} P"
    with pytest.raises(Exception, match="SYNTAX_ERROR"):
        MODAL.parse(node.to_unicode_str())


def test_an_agent_with_a_sort_keeps_its_sort():
    node = beta_reduce(SORTED_MODAL.parse("(λx. K_x P)(bob:Human)"))
    assert node == Knows(SortedConstant("bob", "Human"), P)
    assert node.to_unicode_str() == "K_{bob:Human} P"


@pytest.mark.parametrize("agent, text", [
    (Constant("alice"), "K_alice P"), (Constant("a"), "K_a P"), (X, "K_x P"),
])
def test_an_agent_that_is_a_name_is_written_as_the_name(agent, text):
    assert Knows(agent, P).to_unicode_str() == text


# ---------------------------------------------------------------------------
# One kind of name, one alphabet: an agent and a nominal wherever they stand
# ---------------------------------------------------------------------------

NAMES = ["a", "k2", "alice", "carol_smith", "éva", "świątek", "2pac", "北"]


@pytest.mark.parametrize("name", NAMES)
@pytest.mark.parametrize("operator", [Knows, Believes, Says, Wants])
def test_an_agent_of_a_group_is_an_agent_of_every_operator(name, operator):
    # What E_{…} reads as an agent, K_, B_, Say_ and Want_ read as the same agent.
    agent = MODAL.parse(f"E_{{{name}}} P").group[0]
    assert agent == Constant(name)
    node = operator(agent, P)
    assert MODAL.parse(node.to_unicode_str()) == node


@pytest.mark.parametrize("name", NAMES)
def test_a_bare_nominal_and_the_world_of_at_have_one_alphabet(name):
    nominal = MODAL.parse(f"◇{name}").formula
    assert nominal == Nominal(name)
    for node in (At(nominal, P), Down(nominal, Diamond(At(nominal, And(P, nominal))))):
        assert MODAL.parse(node.to_unicode_str()) == node


@pytest.mark.parametrize("text", ["K_Alice P", "@World P", "Say_ P"])
def test_what_is_no_name_is_still_refused(text):
    with pytest.raises(Exception, match="SYNTAX_ERROR"):
        MODAL.parse(text)


def test_an_upper_case_word_after_the_prefix_is_still_a_predicate():
    assert MODAL.parse("K_Alice(x)") == Atom("K_Alice", (X,))


# ---------------------------------------------------------------------------
# A name the text would bind otherwise than the node does
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("node", [
    Quantifier("∀", Variable("a"), Knows(Constant("a"), Q)),            # reads as the bound agent
    Quantifier("∀", Variable("a"), EverybodyKnows((Constant("a"),), Q)),
    Quantifier("∀", Variable("a"), Quantifier("∃", X, Knows(Constant("a"), Q))),
    Lambda(LambdaVar("a"), Knows(Constant("a"), Q)),                    # reads as the parameter
    Lambda(LambdaVar("P"), And(LambdaVar("P"), P)),
    Lambda(LambdaVar("P"), Atom("Pos", (PredicateTerm("P"),))),
    Lambda(LambdaVar("x"), Atom("P", (X,))),
    Lambda(LambdaVar("f"), Atom("P", (Function("f", (X,)),))),
    Lambda(LambdaVar("i"), Diamond(Nominal("i"))),
    Lambda(LambdaVar("x"), Quantifier("∀", X, Atom("P", (LambdaVar("x"),)))),   # as the variable
    Lambda(LambdaVar("P"), SecondOrderQuantifier("∀", "P", 0, LambdaVar("P"))),
])
def test_a_node_whose_text_would_bind_a_name_is_refused(node):
    with pytest.raises(ValueError, match="binder of the same name"):
        node.to_unicode_str()
    # A key is no formula text; it is written as it always was.
    assert key_text(node)


@pytest.mark.parametrize("parser, node", [
    # The same names where the binder of the name does bind them, or cannot.
    (MODAL, Quantifier("∀", Variable("a"), Knows(Variable("a"), Q))),
    (MODAL, And(Quantifier("∀", Variable("a"), Q), Knows(Constant("a"), Q))),
    (MODAL, Lambda(LambdaVar("a"), Knows(LambdaVar("a"), Q))),
    (MODAL, Lambda(LambdaVar("x"), Quantifier("∀", X, Atom("P", (X,))))),
    (MODAL, Down(Nominal("i"), Diamond(Nominal("i")))),
    (FOL, Lambda(LambdaVar("foo"), Atom("P", (Constant("foo"), LambdaVar("foo"))))),
    (FOL, Quantifier("∀", X, Atom("P", (Constant("x"), X)))),
])
def test_a_node_whose_names_are_bound_as_the_text_says_reads_back(parser, node):
    assert parser.parse(node.to_unicode_str()) == node


def test_a_constant_under_a_parameter_of_its_name_is_quoted():
    node = Lambda(LambdaVar("foo"), Atom("P", (Constant("foo"), LambdaVar("foo"))))
    assert node.to_unicode_str() == "λfoo. P('foo', foo)"
    assert key_text(node) == "λfoo. P(foo, foo)"
    # Outside the scope of the λ the word is the constant, as ever.
    assert Atom("P", (Constant("foo"),)).to_unicode_str() == "P(foo)"


# ---------------------------------------------------------------------------
# LaTeX: every special character of every name is escaped
# ---------------------------------------------------------------------------

# The ten characters LaTeX does not print as themselves, each in a name "a?b", and the math-mode
# text for it (a backslash and a circumflex have no one-character escape in math mode).
SPECIALS = {"\\": "a\\backslash b", "{": "a\\{b", "}": "a\\}b", "$": "a\\$b", "&": "a\\&b",
            "#": "a\\#b", "%": "a\\%b", "_": "a\\_b", "^": "a\\hat{\\ }b", "~": "a\\tilde{\\ }b"}


@pytest.mark.parametrize("special", sorted(SPECIALS))
def test_every_place_that_writes_a_name_escapes_it(special):
    name, text = f"a{special}b", SPECIALS[special]
    variable = Variable(name)
    holders = {
        "constant": Atom("P", (Constant(name),)),
        "sorted constant": Atom("P", (SortedConstant(name, "S"),)),
        "sort of a constant": Atom("P", (SortedConstant("c", name),)),
        "sort of a quantifier": SortedQuantifier("∀", X, name, P),
        "variable": Quantifier("∀", variable, Atom("P", (variable,))),
        "predicate": Atom(name, (X,)),
        "proposition": Atom(name, ()),
        "bound predicate": SecondOrderQuantifier("∀", name, 0, Atom(name, ())),
        "function": Atom("P", (Function(name, (X,)),)),
        "parameter": Lambda(LambdaVar(name), Atom("P", (LambdaVar(name),))),
        "agent": Knows(Constant(name), P),
        "group agent": EverybodyKnows((Constant(name),), P),
        "nominal": At(Nominal(name), Nominal(name)),
    }
    for place, node in holders.items():
        latex = node.to_latex()
        assert text in latex, place
        assert name not in latex.replace(text, ""), place


def test_a_percent_sign_does_not_comment_out_the_rest():
    assert FOL.parse("P('50% off') ∧ Q(a)").to_latex() == "P(50\\% off) \\land Q(a)"
