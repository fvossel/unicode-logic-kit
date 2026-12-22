r"""The intuitionistic theory: a letter is a whole atom, and a verdict is one that was reached.

``to_isabelle_intuitionistic`` states the S4 translation of a formula and proves it, or says why there
is no proof. The lemma has to be the translation of THAT formula, so ``P(a)`` and ``P(b)`` are two letters,
and "there is no proof" has to come from a decision and not from a clock.
"""

import re

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit._deadline import SearchTimeout
from unicode_logic_kit.atp import lj
from unicode_logic_kit.fol.nodes import And, Atom, Constant, Implies, Number, SortedConstant
from unicode_logic_kit.hol import intuitionistic
from unicode_logic_kit.hol.intuitionistic import (
    gmt_validity_matches_int_valid, to_isabelle_intuitionistic,
)

BOX, IMP = r"\<^bold>\<box>", r"\<^bold>\<rightarrow>"
PROVED, REFUTED, OPEN = "by ((metis r_refl r_trans; fail)", "NOT intuitionistically valid", "UNDECIDED"


def P(*names):
    return Atom("P", [Constant(name) for name in names])


def letters(theory):
    return re.findall(r'^consts (\S+) :: "\\<sigma>"', theory, flags=re.M)


def goal(theory):
    return re.search(r'lemma gmt_goal: "\\<lfloor> (.*) \\<rfloor>"', theory).group(1)


@pytest.mark.parametrize("left, right, names", [
    (P("a"), P("b"), ["P_a", "P_b"]),
    (P(), P("a"), ["P", "P_a"]),
    (P("a", "b"), P("b", "a"), ["P_a__b", "P_b__a"]),
    (P("a"), Atom("Q", [Constant("a")]), ["P_a", "Q_a"]),
], ids=["another argument", "no argument", "another order", "another predicate"])
def test_two_atoms_are_two_letters(left, right, names):
    # T(A → B) = □(□A → □B) for letters. A → B is not valid for two letters: a stage that forces A
    # and not B refutes it.
    theory = to_isabelle_intuitionistic(Implies(left, right))
    assert letters(theory) == names
    assert goal(theory) == f"({BOX}(({BOX}{names[0]}) {IMP} ({BOX}{names[1]})))"
    assert REFUTED in theory and "\n  oops" in theory


def test_one_atom_is_one_letter_wherever_it_occurs():
    theory = to_isabelle_intuitionistic(Implies(P("a"), P("a")))
    assert letters(theory) == ["P_a"]
    assert goal(theory) == f"({BOX}(({BOX}P_a) {IMP} ({BOX}P_a)))"
    assert PROVED in theory


def test_two_atoms_that_print_alike_are_refused():
    # the numeral 1 and a constant named 1 are two terms with one text
    with pytest.raises(NotImplementedError, match="two different atoms have one key"):
        to_isabelle_intuitionistic(Implies(Atom("P", [Number(1)]), P("1")))


def test_the_membership_of_a_sorted_constant_is_a_hypothesis_of_the_lemma():
    # s:Human is the constant s, and Human(s) holds: Mortal(s:Human) → Human(s) is the valid
    # Human(s) → (Mortal(s) → Human(s))
    s = SortedConstant("s", "Human")
    theory = to_isabelle_intuitionistic(
        Implies(Atom("Mortal", [s]), Atom("Human", [Constant("s")])))
    inner = f"({BOX}(({BOX}Mortal_s) {IMP} ({BOX}Human_s)))"
    assert goal(theory) == f"({BOX}(({BOX}Human_s) {IMP} {inner}))"
    assert PROVED in theory


@pytest.mark.parametrize("name", ["True", "False"])
def test_a_letter_does_not_take_the_name_the_theory_has_for_a_truth_constant(name):
    # ⊤ is written (λ_. True) in the same lemma; "consts True :: σ" would change what that says
    theory = to_isabelle_intuitionistic(Implies(Atom(name, []), Atom("$true", [])))
    assert letters(theory) == [f"p_{name}"]
    assert r"(\<lambda>_. True)" in goal(theory)


# ¬(R ∨ Q) gives ¬R and ¬Q. Assume Q ↔ P: then ¬P, and two refuted formulas are equivalent, so
# R ↔ P, against ¬(R ↔ P). So the first is valid, and so is it under a further premise. In the third,
# ¬(R ∨ P) refutes R and P, so P → R holds; R → Q holds too, because R is refuted.
VALID = [
    "¬(R ↔ P) ∧ ¬(R ∨ Q) → ¬(Q ↔ P)",
    "¬(R ↔ P) ∧ ¬(R ∨ Q) → (Q ∨ Q → R ∨ P) → ¬(Q ↔ P)",
    "((¬Q → Q → R) → ¬¬Q) → ¬(R ∨ P) → (P → R ↔ R → Q)",
]


@pytest.mark.parametrize("source", VALID)
def test_a_valid_formula_is_proved_whatever_a_solver_would_need(source):
    theory = to_isabelle_intuitionistic(MSFLParser().parse(source))
    assert PROVED in theory and REFUTED not in theory


def test_a_search_that_ran_out_of_time_is_no_refutation(monkeypatch):
    def out_of_time(premises, conclusion, *, timeout=None):
        raise SearchTimeout("no answer")

    monkeypatch.setattr(lj, "int_prove", out_of_time)
    theory = to_isabelle_intuitionistic(Implies(P("a"), P("a")), timeout=7)
    assert OPEN in theory and "within 7 ms" in theory
    assert REFUTED not in theory and "\n  oops" in theory


def test_the_cross_check_neither_agrees_nor_disagrees_without_a_verdict(monkeypatch):
    # The S4 side of an invalid formula (excluded middle) and of a valid one, with the solver silent:
    # the tableau decides them, and only when it does not either there is no answer.
    parse = MSFLParser().parse
    monkeypatch.setattr(intuitionistic, "gmt_is_s4_valid", lambda formula, timeout=0: False)
    assert gmt_validity_matches_int_valid(parse("P ∨ ¬P")) is True
    assert gmt_validity_matches_int_valid(parse("P ∧ Q → Q ∧ P")) is True
    from unicode_logic_kit.atp import modal_tableau
    monkeypatch.setattr(modal_tableau, "modal_decide", lambda *args, **options: "unknown")
    with pytest.raises(SearchTimeout, match="undecided"):
        gmt_validity_matches_int_valid(parse("P ∧ Q → Q ∧ P"))


def test_a_name_beyond_ascii_is_transliterated():
    # ö is U+00F6 and ß is U+00DF
    theory = to_isabelle_intuitionistic(And(Atom("Größe", []), Atom("Größe", [])))
    assert letters(theory) == ["Gru00f6u00dfe"]
