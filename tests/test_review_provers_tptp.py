"""TPTP and TSTP: what is written reads back as the caller's symbols, and a proof is read as it is written."""

import itertools

import pytest

from unicode_logic_kit.atp import twee_entailment
from unicode_logic_kit.atp._tff_problem import generate_tff_arith_problem
from unicode_logic_kit.atp._tptp_problem import apply_reverse_tptp, generate_tptp_problem_with_mapping
from unicode_logic_kit.atp.protocol import get_backend
from unicode_logic_kit.atp.resolution_check import ResolutionDerivation, ResolutionStep
from unicode_logic_kit.atp.tptp_ncl import to_tptp_ncl
from unicode_logic_kit.atp.tptp_tff import generate_tff_problem_with_mapping, infer_tff_signature
from unicode_logic_kit.atp.tstp import (
    _to_tstp_with_mapping, parse_tstp_derivation, relevant_premises_from_tstp, reverse_map_derivation, to_tstp,
)
from unicode_logic_kit.atp.tstp_check import _formula_alpha_equal, check_tstp_derivation
from unicode_logic_kit.fol.nodes import (
    And, Atom, Box, Constant, Function, Implies, Not, Number, Quantifier, SortedQuantifier, Variable,
)
from unicode_logic_kit.fol.tptp_input import parse_tptp_formula

A, B, X, Y = Constant("a"), Constant("b"), Variable("x"), Variable("y")


# --- the way back from a written name --------------------------------------------------------------------

WRITERS = {"fof": generate_tptp_problem_with_mapping, "tf0": generate_tff_problem_with_mapping,
           "tfa": generate_tff_arith_problem}


@pytest.mark.parametrize("writer", WRITERS.values(), ids=WRITERS)
@pytest.mark.parametrize("atom", [
    Atom("hasChild", [Constant("Alice"), Constant("Bob")]),        # legal words in the other case
    Atom("HasChild", [Constant("alice"), Constant("bob")]),        # words the text gives back as they are
    Atom("has-child", [Constant("Zoë"), Function("Father", [Constant("Zoë")])]),
    Atom("agent", [Constant("Agent")]),                            # one word for a predicate and a constant
])
def test_a_formula_comes_back_from_its_own_text(writer, atom):
    text, names = writer([], atom)
    line = next(line for line in text.splitlines() if "conjecture" in line)
    written = line[line.index("conjecture,") + len("conjecture,"):line.rindex(")")]
    assert apply_reverse_tptp(parse_tptp_formula(written), names) == atom


@pytest.mark.parametrize("writer", WRITERS.values(), ids=WRITERS)
def test_two_legal_names_with_one_word_are_still_refused(writer):
    with pytest.raises(NotImplementedError, match="Alice.*alice|alice.*Alice"):
        writer([Atom("P", [Constant("Alice")])], Atom("P", [Constant("alice")]))


def test_twee_proves_an_equation_between_capitalised_constants(monkeypatch):
    # Alice = Bob ⊢ Alice = Bob. Twee prints the words of the text, alice and bob.
    output = ("The conjecture is true! Here is a proof.\n\nAxiom 1 (premise_1): alice = bob.\n\n"
              "Goal 1 (goal): alice = bob.\nProof:\n  alice\n= { by axiom 1 (premise_1) }\n  bob\n\n"
              "RESULT: Theorem (the conjecture is true).\n")
    monkeypatch.setattr(twee_entailment, "_spawn_twee", lambda *a, **k: (output, "", False))
    same = Atom("=", [Constant("Alice"), Constant("Bob")])
    assert get_backend("twee").decide(same, [same]).status == "proved"


# --- to_tstp with the map of another text -----------------------------------------------------------------

def _refutation(literal):
    positive, negative = frozenset({literal}), frozenset({Not(literal)})
    return ResolutionDerivation((positive, negative), (
        ResolutionStep(1, positive, "input"), ResolutionStep(2, negative, "input"),
        ResolutionStep(3, frozenset(), "resolve", (1, 2))))


def _map_of(atom):
    return generate_tptp_problem_with_mapping([atom], atom)[1]


def test_a_minted_word_is_not_one_the_reused_map_has_given_away():
    # The proof's constant agent must give way to the predicate agent; agent_term is the map's.
    literal = Atom("Agent", [Constant("agent")])
    text, names = _to_tstp_with_mapping(_refutation(literal), _map_of(Atom("P", [Constant("agent_term")])))
    assert text.splitlines()[0] == "cnf(c1, plain, agent(agent_term2))."
    assert names.term == {"agent_term": "agent_term", "agent": "agent_term2"}
    assert reverse_map_derivation(parse_tstp_derivation(text), names).steps[0].formula == literal


@pytest.mark.parametrize("in_the_map, in_the_proof", [
    (Number(1), Constant("1")), (Constant("1"), Number(1)), (Constant("Foo"), Constant("foo")),
    (Constant("foo"), Function("Foo", [A])),
])
def test_two_symbols_that_would_share_a_word_are_refused(in_the_map, in_the_proof):
    if in_the_map == Constant("foo"):
        # Here the proof's symbol has no claim to the word yet, so it gets one of its own.
        text, names = _to_tstp_with_mapping(_refutation(Atom("P", [in_the_proof])), _map_of(Atom("P", [in_the_map])))
        assert names.term["foo"] == "foo" and names.term["Foo"] == "foo2" and "p(foo2(a))" in text
        return
    with pytest.raises(NotImplementedError, match="to_tstp"):
        to_tstp(_refutation(Atom("P", [in_the_proof])), name_map=_map_of(Atom("P", [in_the_map])))


# --- the layout of a statement ------------------------------------------------------------------------------

PROOF = """fof(premise_1, axiom, p(a){gap}){end}
fof(premise_2, axiom, ![X]: (p(X) => q(X)){gap}){end}
fof(goal, conjecture, q(a){gap}){end}
fof(n, negated_conjecture, ~q(a), inference(negated_conjecture, [status(cth)], [goal]){gap}){end}
fof(r, plain, $false{gap}, inference(resolution, [status(thm)], [premise_1, premise_2, n]){gap}){end}
"""


@pytest.mark.parametrize("gap", ["", " ", " % a note, with (a bracket and 'a quote\n", " /* a, b) */ "])
@pytest.mark.parametrize("end", [".", " .", "\n.", " % (end\n ."])
def test_white_space_and_comments_mean_nothing(gap, end):
    text = PROOF.format(gap=gap, end=end)
    steps = parse_tstp_derivation(text).steps
    assert [step.name for step in steps] == ["premise_1", "premise_2", "goal", "n", "r"]
    assert steps[1].formula == parse_tptp_formula("![X]: (p(X) => q(X))")
    assert steps[-1].parents == ("premise_1", "premise_2", "n")
    # q(a) follows from the two premises together and from neither alone.
    assert relevant_premises_from_tstp(text, 2) == (0, 1)


# --- the entries of a parent list ---------------------------------------------------------------------------

def _proof_with_parents(parents, first="premise_1"):
    return (f"fof({first}, axiom, p(a), file('x.p', {first})).\n"
            "fof(premise_2, axiom, ~p(a), file('x.p', premise_2)).\n"
            f"fof(r, plain, $false, inference(resolution, [status(thm)], [{parents}])).\n")


@pytest.mark.parametrize("parents, named", [
    ("premise_1, premise_2", ("premise_1", "premise_2")),
    ("premise_1:[bind(X, $fot(a))], premise_2", ("premise_1", "premise_2")),
    ("premise_2, premise_1 : [a, (b)]", ("premise_2", "premise_1")),
    ("file('x.p', premise_1), premise_2", ("premise_2",)),
    ("inference(nnf, [], [premise_1]), premise_2, theory(equality)", ("premise_2",)),
    ("[premise_1, premise_2]", ()),
    ("premise_1, premise_2, introduced(definition, [new_symbols(naming, [s])])", ("premise_1", "premise_2")),
])
def test_a_parent_entry_is_read_by_its_grammar(parents, named):
    text = _proof_with_parents(parents)
    assert parse_tstp_derivation(text).steps[-1].parents == named
    assert relevant_premises_from_tstp(text, 2) == (0, 1)      # p(a) and ¬p(a): both are needed


@pytest.mark.parametrize("name", ["rule (modus ponens)", "a, b", "x:[y]", "it's [1]", "inference(r,[],[])"])
def test_a_quoted_name_is_a_name_whatever_it_holds(name):
    quoted = "'" + name.replace("'", "\\'") + "'"
    text = _proof_with_parents(f"{quoted}, premise_2", first=quoted)
    _, names = generate_tptp_problem_with_mapping(
        [Atom("P", [A]), Not(Atom("P", [A]))], Atom("Q", [A]), premise_names=[name, "premise_2"])
    assert parse_tstp_derivation(text).steps[-1].parents == (quoted, "premise_2")
    assert relevant_premises_from_tstp(text, 2, names) == (0, 1)


@pytest.mark.parametrize("parents", [
    "premise_2, creator(someone)", "premise_2, unheard_of(premise_1)", "premise_2, introduced(assumption, [])",
    "premise_2, premise_1 premise_1", "premise_2, elsewhere",
])
def test_a_parent_that_is_not_understood_leaves_the_relevance_open(parents):
    assert relevant_premises_from_tstp(_proof_with_parents(parents), 2) is None


@pytest.mark.parametrize("role, source, expected", [
    ("plain", "", None),                                   # a leaf that says neither what it is nor whence
    ("hypothesis", ", file('x.p', premise_1)", (0, 1)),    # an axiom under another role name
    ("axiom", ", introduced(theory_axiom, [])", (1,)),     # the prover's own, no premise of the caller's
])
def test_no_leaf_is_passed_over_in_silence(role, source, expected):
    text = _proof_with_parents("f1, premise_2").replace(
        "fof(premise_1, axiom, p(a), file('x.p', premise_1)).", f"fof(f1, {role}, p(a){source}).")
    assert relevant_premises_from_tstp(text, 2) == expected


# --- the checker ---------------------------------------------------------------------------------------------

def _check(proof, premises, goal):
    return check_tstp_derivation(parse_tstp_derivation(proof), [parse_tptp_formula(p) for p in premises],
                                 parse_tptp_formula(goal))


def test_a_leaf_that_only_looks_like_the_premise_is_not_accepted():
    # ∀Z ∃Z p(Z) says ∃Z p(Z), since the inner binder is the one in force: {0,1} with p = {0} and a = 1
    # satisfies it and falsifies p(a). The leaf ∀X ∃Y p(X) says ∀X p(X).
    result = _check("""fof(f1,axiom,( ! [X] : ? [Y] : p(X) ),file('a.p',premise_1)).
fof(f2,conjecture,( p(a) ),file('a.p',goal)).
fof(f3,negated_conjecture,( ~p(a) ),inference(negated_conjecture,[],[f2])).
fof(f4,plain,( ! [X] : p(X) ),inference(rectify,[],[f1])).
fof(f5,plain,( ~p(a) ),inference(cnf_transformation,[],[f3])).
fof(f6,plain,( $false ),inference(resolution,[],[f4,f5])).
""", ["![Z]: ?[Z]: p(Z)"], "p(a)")
    assert not result.verified and not result.refuted and "'f1' (leaf)" in result.error


def _nameless(node, binders=()):
    """The formula with each bound variable replaced by its distance to its binder."""
    if isinstance(node, Quantifier):
        return (node.type, _nameless(node.formula, (node.variable.name,) + binders))
    if isinstance(node, And):
        return ("and", _nameless(node.left, binders), _nameless(node.right, binders))
    return (node.predicate,) + tuple(
        binders.index(v.name) if v.name in binders else v.name for v in node.args)


def test_alpha_equality_is_equality_of_the_nameless_forms():
    names = [Variable(n) for n in "xyz"]
    atoms = [Atom("R", pair) for pair in itertools.product(names, repeat=2)]
    formulas = [Quantifier("∀", v, Quantifier("∃", w, atom)) for v in names for w in names for atom in atoms]
    formulas += [And(Quantifier("∀", v, atoms[1]), atoms[1]) for v in names]
    for one, other in itertools.product(formulas, repeat=2):
        assert _formula_alpha_equal(one, other) == (_nameless(one) == _nameless(other)), (one, other)


def test_a_name_stated_twice_does_not_license_a_circle():
    # f2 "follows" from the f1 below it, which "follows" from f2. P(a) does not entail Q(b).
    circle = """fof(f1,axiom,p(a),file('a.p',premise_1)).
fof(f2,plain,$false,inference(rectify,[],[f1])).
fof(f1,plain,$false,inference(rectify,[],[f2])).
"""
    result = _check(circle, ["p(a)"], "q(b)")
    assert not result.verified and not result.refuted
    assert [step.ok for step in result.steps] == [True, False, False]
    # Harmless in itself, a repeated statement still leaves its citations open.
    repeated = _check("fof(f1,axiom,p(a),file(x,y)).\n" * 2, ["p(a)"], "q(b)")
    assert not repeated.verified and "more than once" in repeated.error


def test_the_relevance_walk_does_not_choose_between_two_statements_of_a_name():
    text = _proof_with_parents("premise_1, premise_2")
    assert relevant_premises_from_tstp(text + "fof(premise_1, axiom, q(b)).\n", 2) is None
    assert relevant_premises_from_tstp(text + text, 2) == (0, 1)      # the same proof printed twice


# --- the non-classical writer ---------------------------------------------------------------------------------

def test_the_variables_of_a_modal_problem_are_checked_over_the_whole_formula():
    # ∀x ∀X (P(x) → P(X)) is false in {0,1} with P = {0}; written with one variable it is a tautology.
    clash = Quantifier("∀", X, Quantifier("∀", Variable("X"), Implies(Atom("P", [X]), Atom("P", [Variable("X")]))))
    with pytest.raises(NotImplementedError, match="'x' and the variable 'X'"):
        to_tptp_ncl(Box(clash))
    # A variable with no TPTP spelling is renamed with its binder.
    text = to_tptp_ncl(Quantifier("∀", Variable("ä"), Box(Atom("P", [Variable("ä")]))))
    assert "! [X0: $i] : ([.] p(X0))" in text


@pytest.mark.parametrize("sort", ["Größe", "has-part", "2D", "New York", ""])
def test_a_sort_that_is_no_tptp_word_is_refused_by_name(sort):
    with pytest.raises(NotImplementedError, match="to_tptp_ncl"):
        to_tptp_ncl(SortedQuantifier("∀", X, sort, Atom("P", [X])))


def test_the_name_of_the_conjecture_is_written_as_a_tptp_name():
    text = to_tptp_ncl(Atom("P", []), conjecture_name="My goal")
    assert "tff('My goal_logic',logic," in text and "tff('My goal',conjecture," in text
    assert "tff(c_logic,logic," in to_tptp_ncl(Atom("P", [])) and "tff(c,conjecture," in to_tptp_ncl(Atom("P", []))
    with pytest.raises(ValueError, match="conjecture_name"):
        to_tptp_ncl(Atom("P", []), conjecture_name="")
    with pytest.raises(TypeError, match="conjecture_name"):
        to_tptp_ncl(Atom("P", []), conjecture_name=7)


def test_a_position_without_a_sort_is_none_in_an_inferred_signature():
    human = SortedQuantifier("∀", X, "Human", Atom("Knows", [X, Function("f", [A])]))
    signature = infer_tff_signature([human])
    assert signature.predicates["Knows"].arg_sorts == ("Human", None)
    assert (signature.functions["f"].result_sort, signature.constants["a"].sort) == (None, None)
