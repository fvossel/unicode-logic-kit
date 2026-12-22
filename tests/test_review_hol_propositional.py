r"""The propositional embeddings: what a letter can be, and how often a subformula is written.

These writers have no term semantics: an atom is one letter, named by its text. An identity atom is no
such letter (``a = a`` is valid, a letter is not), and two different atoms with one text would be one
letter. Both are refused by name before anything is written.
"""

import re

import pytest

from unicode_logic_kit.fol.nodes import (
    Atom, Cardinality, Constant, Function, Iff, Implies, Not, Number, Variable, Would,
)
from unicode_logic_kit.hol.deepshallow import AtomConsts
from unicode_logic_kit.hol.deepshallow.conditional import counterfactual_to_deep
from unicode_logic_kit.hol.deepshallow.intuitionistic import (
    int_to_deep, intuitionistic_faithfulness_theory,
)
from unicode_logic_kit.hol.deepshallow.modal import modal_faithfulness_theory, modal_to_deep
from unicode_logic_kit.hol.deepshallow.relevant import rel_to_deep, relevant_faithfulness_theory
from unicode_logic_kit.hol.intuitionistic import gmt_translate, to_isabelle_intuitionistic
from unicode_logic_kit.hol.isabelle_conditional import to_isabelle_conditional, to_thf_conditional
from unicode_logic_kit.hol.isabelle_relevant import to_thf_relevant
from unicode_logic_kit.hol.lean import to_lean_modal_k
from unicode_logic_kit.hol.manyvalued import (
    to_isabelle_k3lp, to_isabelle_k3lp_entailment, to_thf_k3lp, to_thf_k3lp_entailment,
)

A, B = Constant("a"), Constant("b")
p, q = Atom("p", []), Atom("q", [])

DEEP = {
    "modal": lambda f: modal_to_deep(f, AtomConsts()),
    "modal theory": lambda f: modal_faithfulness_theory(formula=f),
    "intuitionistic": lambda f: int_to_deep(f, AtomConsts()),
    "intuitionistic theory": lambda f: intuitionistic_faithfulness_theory(formula=f),
    "relevant": lambda f: rel_to_deep(f, AtomConsts()),
    "relevant theory": lambda f: relevant_faithfulness_theory(formula=f),
    "conditional": lambda f: counterfactual_to_deep(f, p, AtomConsts()),
    "Lean": to_lean_modal_k,
}
MANY_VALUED = {
    "THF matrix": to_thf_k3lp, "Isabelle matrix": to_isabelle_k3lp,
    "THF matrix entailment": lambda f: to_thf_k3lp_entailment([f], p),
    "Isabelle matrix entailment": lambda f: to_isabelle_k3lp_entailment([p], f),
}
ALL = {**DEEP, **MANY_VALUED}


@pytest.mark.parametrize("sign", ["=", "≠"])
@pytest.mark.parametrize("route", sorted(ALL))
def test_identity_is_no_letter(route, sign):
    # also below other connectives: the whole formula is looked at first
    with pytest.raises(NotImplementedError, match=sign):
        ALL[route](Implies(p, Not(Atom(sign, [A, B]))))


def test_the_size_of_a_set_is_no_letter():
    # |{x : P(x)}| ≥ 0 holds in every structure; as a letter it would not be valid
    x = Variable("x")
    size = Atom("≥", [Cardinality(x, Atom("P", [x])), Number(0)])
    routes = {**ALL, "GMT": gmt_translate, "Isabelle intuitionistic": to_isabelle_intuitionistic,
              "Isabelle conditional": lambda f: to_isabelle_conditional(Would(f, p)),
              "THF conditional": lambda f: to_thf_conditional(Would(f, p))}
    for route, write in routes.items():
        with pytest.raises(NotImplementedError, match="(?i)cardinality"):
            write(Implies(p, Not(size)))
            pytest.fail(route)


ALIKE = {
    "numeral and constant": (Number(1), Constant("1")),
    "term and constant": (Function("f", (A,)), Constant("f(a)")),
}


@pytest.mark.parametrize("pair", sorted(ALIKE))
@pytest.mark.parametrize("route", sorted(DEEP))
def test_two_atoms_with_one_text_are_refused(route, pair):
    # P(1) → P('1') is not valid; with one letter for both it would be written as P → P
    left, right = (Atom("P", [term]) for term in ALIKE[pair])
    with pytest.raises(NotImplementedError, match="two different atoms have one key|spelled alike"):
        DEEP[route](Implies(left, right))


@pytest.mark.parametrize("route", sorted(DEEP))
def test_an_atom_over_terms_is_a_letter(route):
    text = DEEP[route](Implies(Atom("P", [A]), Atom("P", [B])))
    # two letters, one for each atom
    assert re.search(r"[pP]_a_?\b", text) and re.search(r"[pP]_b_?\b", text)


# --------------------------------------------------------------------------- #
# The size of the text
# --------------------------------------------------------------------------- #

def chain(connective, length):
    """``p0 * (p1 * (… * pn))`` with ``connective`` for ``*``, the nesting on the right."""
    formula = Atom(f"p{length}", [])
    for index in reversed(range(length)):
        formula = connective(Atom(f"p{index}", []), formula)
    return formula


def left_chain(connective, length):
    formula = Atom("p0", [])
    for index in range(1, length + 1):
        formula = connective(formula, Atom(f"p{index}", []))
    return formula


@pytest.mark.parametrize("nest", [chain, left_chain])
@pytest.mark.parametrize("write, connective", [
    (to_thf_relevant, Iff), (to_thf_relevant, Implies), (to_thf_conditional, Would),
    (lambda f: rel_to_deep(f, AtomConsts()), Iff),
], ids=["relevant ↔", "relevant →", "conditional □→", "deep relevant ↔"])
def test_the_text_grows_with_the_formula_and_not_with_its_power(write, connective, nest):
    # Twice as many connectives, about twice the text. Written out, each level copies a side two to four
    # times, so eight levels are at least 2^4 times the text of four.
    sizes = [len(write(nest(connective, length))) for length in (2, 4, 8)]
    assert sizes[2] - sizes[1] < 3 * (sizes[1] - sizes[0])


def test_a_side_that_is_a_letter_is_written_in_place():
    # nothing is defined where nothing is copied but a name
    for text in (to_thf_relevant(Implies(p, q)), to_thf_conditional(Would(p, q))):
        assert "sub1" not in text


def test_the_beta_redex_of_a_nested_biconditional_is_the_biconditional():
    # (λa b. (a → b) ∧ (b → a)) A B is (A → B) ∧ (B → A); A is p ↔ q, spelled out, and B is q
    inner = "(AndD (ImpD (Atm p_p) (Atm p_q)) (ImpD (Atm p_q) (Atm p_p)))"
    assert rel_to_deep(Iff(p, q), AtomConsts()) == inner
    assert rel_to_deep(Iff(Iff(p, q), q), AtomConsts()) == (
        r"((\<lambda>a b. (AndD (ImpD a b) (ImpD b a))) " + inner + " (Atm p_q))")


def bodies(text):
    """What a relevant problem says of its goal at a normal world, and of each named subformula."""
    goal = re.search(r"goal, conjecture, \( wellformed => \( ! \[X: w\] : \( \( n @ X \) => (.*) \) \) \)\)\.",
                     text).group(1)
    named = dict(re.findall(r"definition, \( ! \[X: w\] : \( \( (\w+) @ X \) <=> (.*) \) \)\)\.", text))
    return goal, named


def test_a_named_side_is_defined_by_what_would_be_copied():
    # (p → q) → p with a letter for p → q: the definition of the letter is what p → q is written as at a
    # world, and the goal is that of "letter → p"
    goal, named = bodies(to_thf_relevant(Implies(Implies(p, q), p)))
    assert named == {"sub1": bodies(to_thf_relevant(Implies(p, q)))[0]}
    letter = Atom("sub1", [])
    assert goal == bodies(to_thf_relevant(Implies(letter, p)))[0]


def test_the_letter_of_a_named_side_is_no_letter_of_the_formula():
    # the formula has a letter sub1 of its own
    goal, named = bodies(to_thf_relevant(Implies(Implies(p, Atom("sub1", [])), p)))
    assert list(named) == ["sub2"] and "sub1" in named["sub2"] and "sub2" in goal
