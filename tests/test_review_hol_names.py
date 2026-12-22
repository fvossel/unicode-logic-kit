r"""How a name of a formula reaches Isabelle and THF: legal characters, no reserved word, no two alike.

The rules of the targets, from their sources. Isabelle: an identifier has an ASCII letter first, then
letters, digits, ``_`` and ``'``; ``Pure/name.ML`` calls a name that ends in ``_`` internal, and the
parser refuses it (``Bad name: "r_"``). A string literal holds printable ASCII
(``HOL/Tools/string_syntax.ML``). TPTP: a functor is ``[a-z][A-Za-z0-9_]*``.
"""

import re
from functools import reduce

import pytest

from unicode_logic_kit.fol.nodes import (
    And, Atom, Box, Cardinality, Constant, Implies, Not, Number, Or, Tensor, Variable,
)
from unicode_logic_kit.hol import (
    to_isabelle_fol, to_isabelle_free, to_isabelle_ill, to_isabelle_msfol, to_thf_fol, to_thf_free,
)
from unicode_logic_kit.hol._isabelle_words import ISABELLE_WORDS
from unicode_logic_kit.hol.deepshallow.intuitionistic import intuitionistic_faithfulness_theory
from unicode_logic_kit.hol.deepshallow.modal import modal_faithfulness_theory
from unicode_logic_kit.hol.deepshallow.qml import qml_deep_faithfulness_theory
from unicode_logic_kit.hol.deepshallow.relevant import relevant_faithfulness_theory
from unicode_logic_kit.hol.ho_modal import to_isabelle_ho_modal, to_thf_ho_modal
from unicode_logic_kit.hol.intuitionistic import to_isabelle_intuitionistic
from unicode_logic_kit.hol.isabelle_conditional import (
    isabelle_conditional_theory, to_thf_conditional,
)
from unicode_logic_kit.hol.isabelle_modal import isabelle_modal_theory, to_isabelle_modal
from unicode_logic_kit.hol.isabelle_relevant import to_isabelle_relevant, to_thf_relevant
from unicode_logic_kit.hol.manyvalued import (
    to_isabelle_k3lp, to_isabelle_matrix, to_thf_k3lp, to_thf_matrix,
)
from unicode_logic_kit.hol.secondorder import to_isabelle_so, to_thf_so
from unicode_logic_kit.hol.thf_modal import to_thf_modal_full
from unicode_logic_kit.hol.thirdorder import to_isabelle_to, to_thf_to
from unicode_logic_kit.semantics.matrix import TruthMatrix

# Thirteen names, and what each is there for: letters beyond ASCII, signs, an underscore in front, an
# underscore that a sign becomes at the end, the relation of the modal theories and its numbered variant,
# a constant of HOL the writers print, a word of the syntax, a sign alone, and two names with one word.
NAMES = ["Größe", "C++", "_sk0", "Wet?", "r", "r_2", "True", "open", "card", "finite", "+",
         "a b", "a_b"]
LETTERS = [Atom(name, []) for name in NAMES]
FORMULA = Implies(reduce(And, LETTERS), LETTERS[0])

LEGAL_ISABELLE = re.compile(r"[A-Za-z]([A-Za-z0-9_']*[A-Za-z0-9'])?")
LEGAL_FUNCTOR = re.compile(r"[a-z][A-Za-z0-9_]*")


def without_comments(theory):
    return re.sub(r"\(\*.*?\*\)", "", theory, flags=re.S)


ISABELLE_WRITERS = {
    "fol": to_isabelle_fol, "msfol": to_isabelle_msfol, "free": to_isabelle_free,
    "second-order": to_isabelle_so, "third-order": to_isabelle_to,
    "modal": isabelle_modal_theory, "third-order modal": to_isabelle_ho_modal,
    "intuitionistic": to_isabelle_intuitionistic, "relevant": to_isabelle_relevant,
    "conditional": isabelle_conditional_theory,
    "deep modal": lambda f: modal_faithfulness_theory(formula=f),
    "deep relevant": lambda f: relevant_faithfulness_theory(formula=f),
    "deep intuitionistic": lambda f: intuitionistic_faithfulness_theory(formula=f),
    "deep quantified modal": lambda f: qml_deep_faithfulness_theory(formula=f),
}

#: What each theory declares for itself with ``consts``, next to the letters of the formula.
OWN = {
    "third-order modal": {"R"}, "intuitionistic": {"r"}, "relevant": {"R", "N", "star"},
    "conditional": {"Sel"}, "free": {"D", "denotes", "existsBang"},
    "deep modal": {"Vval", "Racc"}, "deep relevant": {"Vval", "Rrel", "Nrm", "Star"},
    "deep intuitionistic": {"Vval", "Leq"},
    "deep quantified modal": {"Vval", "Racc", "Cint", "Dset"},
}


@pytest.mark.parametrize("writer", sorted(ISABELLE_WRITERS))
def test_every_letter_has_a_constant_of_its_own_that_isabelle_reads(writer):
    text = without_comments(ISABELLE_WRITERS[writer](FORMULA))
    assert text.isascii()
    declared = re.findall(r"^\s*consts (\S+) ::", text, flags=re.M)
    assert len(declared) == len(set(declared))
    for name in declared:
        assert LEGAL_ISABELLE.fullmatch(name), name
        assert name not in ISABELLE_WORDS | {"True", "False", "card", "finite"}
    assert len(set(declared) - OWN.get(writer, set())) == len(NAMES)


THF_WRITERS = {
    "fol": to_thf_fol, "free": to_thf_free, "second-order": to_thf_so, "third-order": to_thf_to,
    "modal": to_thf_modal_full, "third-order modal": to_thf_ho_modal,
    "relevant": to_thf_relevant, "conditional": to_thf_conditional,
}


@pytest.mark.parametrize("writer", sorted(THF_WRITERS))
def test_every_letter_has_a_functor_of_its_own_that_tptp_reads(writer):
    text = "\n".join(line for line in THF_WRITERS[writer](FORMULA).splitlines()
                     if not line.startswith("%"))
    assert text.isascii()
    declared = re.findall(r"thf\([^,]+, type, \( *(\S+) :", text)
    assert len(declared) == len(set(declared)) >= len(NAMES)
    assert [name for name in declared if not LEGAL_FUNCTOR.fullmatch(name)] == []


@pytest.mark.parametrize("name, word", [
    ("socrates", "socrates"),
    ("_sk0", "p_sk0"),       # an underscore first is a variable of neither target, and no name
    ("-3", "p_3"),
    ("Größe", "gru00f6u00dfe"),      # ö is U+00F6, ß is U+00DF
])
def test_the_writers_of_free_logic_and_first_order_logic_name_alike(name, word):
    formula = Atom("P", (Constant(name),))
    assert f"thf({word}_decl, type, ( {word} : $i ))." in to_thf_fol(formula)
    assert re.search(rf"\b{word} :", to_thf_free(formula))
    assert f'consts {word} ::' in to_isabelle_fol(formula)
    assert f'consts {word} ::' in to_isabelle_free(formula)


def test_a_free_variable_is_no_relation_of_the_theory():
    # r, d, t and n are the accessibility relations of the modal theory; the parameter r is an entity
    text = to_isabelle_modal(Box(Atom("P", (Variable("r"),))))
    assert "consts r ::" in text and "(p (r_2::e))" in text
    assert "(r::e)" not in text


def test_a_predicate_named_card_leaves_the_cardinality_of_hol_alone():
    x = Variable("x")
    text = to_isabelle_so(Atom("=", (Cardinality(x, Atom("Card", (x,))), Number(2))))
    assert 'consts card_2 :: "i \\<Rightarrow> bool"' in text
    assert "(card {x::i. (card_2 x)})" in text


# --------------------------------------------------------------------------- #
# The many-valued problems
# --------------------------------------------------------------------------- #

def test_the_valuation_variables_of_a_matrix_problem_are_legal_and_distinct():
    # P(a) and Wet? end in a sign; Größe is no ASCII; "a b" and "a_b" have one word
    letters = [Atom("P", (Constant("a"),)), Atom("Wet?", []), Atom("Größe", []), Atom("a b", []),
               Atom("a_b", [])]
    formula = reduce(Or, letters)
    isabelle = without_comments(to_isabelle_k3lp(formula, "LP"))
    # every letter false makes the disjunction false, so the lemma is the refutation
    assert r"\<exists>v_p_a v_wet v_gru00f6u00dfe v_a_b v_a_b_2. " in isabelle
    thf = [line for line in to_thf_k3lp(formula, "LP").splitlines() if not line.startswith("%")]
    assert ("! [V_P_A_: tv, V_WET_: tv, V_GRU00F6U00DFE: tv, V_A_B: tv, V_A_B_2: tv] :"
            in thf[-1])
    assert "\n".join(thf).isascii()


def matrix_with(values):
    """A two-valued matrix whose values have the given names (the first one designated)."""
    top, bottom = values
    table = {(a, b): top if top in (a, b) else bottom for a in values for b in values}
    return TruthMatrix(name="two", values=tuple(values), designated=frozenset({top}),
                       neg={top: bottom, bottom: top}, conj={}, disj=table, impl={}, iff={}, xor={})


def test_the_type_the_values_and_the_connectives_of_a_problem_have_distinct_names():
    # the default name of the value "v" would be "t" + "v", which is the truth-value type
    p = Atom("p", [])
    text = to_thf_matrix(Or(p, Not(p)), matrix_with(["v", "f"]))
    declared = re.findall(r"type, \( (\S+) :", text)
    assert len(declared) == len(set(declared))
    assert declared[0] == "tv" and "tv_1" in declared
    isabelle = to_isabelle_matrix(Or(p, Not(p)), matrix_with(["v", "f"]))
    assert "datatype tv = tv_1 | tf" in isabelle


def test_one_name_for_two_things_is_refused_when_the_caller_gives_it():
    p = Atom("p", [])
    with pytest.raises(ValueError, match="'des' is given to two things"):
        to_thf_matrix(Or(p, Not(p)), matrix_with(["v", "f"]), value_names={"v": "des"})


# --------------------------------------------------------------------------- #
# String literals
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("name, literal", [
    ("A", "''A''"),
    ("Größe", "''Gr{u00f6}{u00df}e''"),
    ("it's", "''it{u0027}s''"),
    ("a\\b", "''a{u005c}b''"),          # the backslash starts a symbol of Isabelle
    ("{u00f6}", "''{u007b}u00f6}''"),   # so that no other name has this literal
])
def test_a_string_literal_of_isabelle_is_ascii_and_tells_two_names_apart(name, literal):
    atom = Atom(name, [])
    text = without_comments(to_isabelle_ill([atom, atom], Tensor(atom, atom)))
    assert f"(IAtom {literal})" in text
    assert text.isascii()


def test_a_formula_in_a_comment_does_not_end_the_comment():
    # Isabelle's comment ends at the first "*)", which the name of a constant may hold
    atom = Atom("P", (Constant("a *) b"),))
    comment = next(line for line in to_isabelle_ill([atom], atom).splitlines()
                   if line.startswith("(* Sequent"))
    assert comment.count("*)") == 1 and comment.endswith("*)")
