r"""What the other tests of the HOL writers read off the text, asked of the real Isabelle and Lean.

Every test here builds a theory (or elaborates a file), so all of them are marked ``isabelle_live`` or
``lean_live`` and are skipped where the tool is missing.
"""

import re
from functools import reduce

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.frames import modal_axiom
from unicode_logic_kit.fol.nodes import And, Atom, Box, Constant, Implies, Knows, Or
from unicode_logic_kit.hol import lean, to_isabelle_fol, to_isabelle_free
from unicode_logic_kit.hol.deepshallow.modal import modal_faithfulness_theory
from unicode_logic_kit.hol.ho_modal import to_isabelle_ho_modal
from unicode_logic_kit.hol.intuitionistic import to_isabelle_intuitionistic
from unicode_logic_kit.hol.isabelle_conditional import isabelle_conditional_theory
from unicode_logic_kit.hol.isabelle_modal import isabelle_modal_theory
from unicode_logic_kit.hol.isabelle_relevant import to_isabelle_relevant
from unicode_logic_kit.hol.isabelle_runner import (
    check_theory, isabelle_available, isabelle_decide_fol, isabelle_decide_modal,
)
from unicode_logic_kit.hol.isabelle_substructural import to_isabelle_ill, to_isabelle_lambek
from unicode_logic_kit.hol.manyvalued import to_isabelle_k3lp
from unicode_logic_kit.hol.secondorder import to_isabelle_so
from unicode_logic_kit.hol.thirdorder import to_isabelle_to

FOL = MSFLParser().parse
MODAL = MSFLParser(modal=True).parse


def isabelle_test(function):
    function = pytest.mark.skipif(not isabelle_available(), reason="no Isabelle installation found")(function)
    return pytest.mark.isabelle_live(function)


def loads(theory):
    name = re.search(r"^theory (\w+)", theory, flags=re.M).group(1)
    result = check_theory(theory, name, session_timeout=180)
    assert result.ok, result.output[-3000:]


# The names of tests/test_review_hol_names.py: every rule of an Isabelle identifier is broken by one.
LETTERS = [Atom(name, []) for name in (
    "Größe", "C++", "_sk0", "Wet?", "r", "r_2", "True", "open", "card", "finite", "+", "a b", "a_b")]
FORMULA = Implies(reduce(And, LETTERS), LETTERS[0])


@isabelle_test
@pytest.mark.parametrize("write", [
    to_isabelle_fol, to_isabelle_free, to_isabelle_so, to_isabelle_to, isabelle_modal_theory,
    to_isabelle_ho_modal, to_isabelle_intuitionistic, to_isabelle_relevant,
    isabelle_conditional_theory, lambda f: modal_faithfulness_theory(formula=f),
], ids=["fol", "free", "second-order", "third-order", "modal", "third-order modal", "intuitionistic",
        "relevant", "conditional", "deep modal"])
def test_a_theory_over_any_names_loads(write):
    loads(write(FORMULA))


@isabelle_test
def test_a_many_valued_theory_over_any_names_is_proved():
    # P(a) ends in a sign, Größe is no ASCII, and "a b" and "a_b" have one word
    letters = [Atom("P", (Constant("a"),)), Atom("Größe", []), Atom("a b", []), Atom("a_b", [])]
    loads(to_isabelle_k3lp(reduce(Or, letters), "LP"))


@isabelle_test
@pytest.mark.parametrize("premises, goal", [
    (["B"], "A ⊸ (B ⊗ A)"),                  # ⊸R
    (["P", "P ⊸ P"], "P"),                   # ⊸L with the part next to it
    (["A", "B", "B ⊸ A", "A ⊸ B"], "A ⊗ B"),
], ids=["LImpR", "LImpL", "two crossed implications"])
def test_a_linear_replay_loads(premises, goal):
    parse = MSFLParser(linear=True).parse
    loads(to_isabelle_ill([parse(premise) for premise in premises], parse(goal)))


@isabelle_test
def test_a_lambek_replay_with_an_under_on_the_right_loads():
    parse = MSFLParser(lambek=True).parse
    loads(to_isabelle_lambek([parse("A \\ B"), parse("B \\ C")], parse("A \\ C")))


@isabelle_test
def test_a_string_with_an_escape_loads():
    # ö and the quote are written as their code points
    atom = Atom("Größe", (Constant("it's"),))
    loads(to_isabelle_ill([atom], atom))


@isabelle_test
def test_a_variable_that_occurs_in_identities_only_is_an_individual():
    # A P and a non-P are two things. Without types ∃x ∃y (x ≠ y) is about another universe.
    formula = FOL("(P(a) ∧ ¬P(b)) → ∃x ∃y (x ≠ y)")
    assert isabelle_decide_fol(formula, native_equality=True).status == "valid"


@isabelle_test
def test_two_witnesses_of_a_counting_quantifier_are_two():
    # by default = is uninterpreted, and the quantifier still counts
    assert isabelle_decide_fol(FOL("(P(a) ∧ ¬P(b)) → ∃≥2 x (P(x) ∨ ¬P(x))")).status == "valid"


@isabelle_test
def test_an_empty_count_means_an_empty_set():
    # |P| = 0 → ¬∃x P(x): with card alone an infinite P would refute it
    formula = MSFLParser(second_order=True).parse("|{x : P(x)}| = 0 → ¬∃x P(x)")
    theory = to_isabelle_so(formula, name="EmptyCount")
    loads(re.sub(r"\n  oops.*", "\n  by auto", theory))


@isabelle_test
@pytest.mark.parametrize("source, mode, status", [
    # a free variable is a parameter that exists here
    ("∃x (x = z)", "varying", "valid"),
    # domains grow along the alethic relation only. A thing that exists where ann looks and not here
    # need not be P there; where all worlds have the same things the formula is valid
    ("∀x K_ann P(x) → K_ann ∀x P(x)", "increasing", "invalid"),
    ("∀x K_ann P(x) → K_ann ∀x P(x)", "constant", "valid"),
])
def test_what_exists_is_what_the_mode_says(source, mode, status):
    assert isabelle_decide_modal(MODAL(source), mode=mode).status == status


@isabelle_test
def test_a_frame_spec_proves_its_axiom_and_nothing_follows_without_it():
    # ◇□p → □◇p is valid exactly on the convergent frames, G(1,1,1,1)
    formula = modal_axiom(".2")
    assert isabelle_decide_modal(formula, frame="G(1,1,1,1)").status == "valid"
    assert isabelle_decide_modal(formula, frame="K").status == "invalid"


@isabelle_test
@pytest.mark.parametrize("spec", ["G(0,0,0,0)", "G(2,0,1,3)"])
@pytest.mark.parametrize("write", [isabelle_modal_theory, to_isabelle_ho_modal])
def test_a_theory_with_a_spec_for_a_world_and_an_agent_loads(write, spec):
    p = Atom("p", [])
    loads(write(And(Box(p), Knows(Constant("a"), p)), frame=spec, systems={"epistemic": spec}))


@pytest.mark.lean_live
@pytest.mark.skipif(not lean.lean_available(), reason="no Lean 4 toolchain found")
@pytest.mark.parametrize("name", ["Measure", "Id", "Trivial", "Flip", "Example", "Export", "Repeat"])
def test_a_lean_file_over_any_name_elaborates(name):
    formula = Implies(Atom(name, (Constant("a"),)), Atom(name, (Constant("a"),)))
    result = lean.check_theory(lean.to_lean_fol(formula), "names")
    assert result.ok, result.output[-2000:]
