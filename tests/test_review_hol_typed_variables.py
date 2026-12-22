r"""Every variable of an Isabelle lemma has the type of the individuals; counting means identity.

HOL's ``=`` is polymorphic. In ``\<forall> x y. x = y`` nothing says that ``x`` is an individual, so
Isabelle gives ``x`` a type variable of its own and the lemma speaks about another universe than the
formula: with ``'a`` read as the one-element type ``unit`` and two individuals,
``(P a ∧ ¬P b) ⟶ (∃x y. x ≠ y)`` is false, although the formula is valid. A binder and a free variable
of the lemma therefore carry ``i`` (``e`` in the free-logic and the first-order modal theory).

A counting quantifier is written with its witnesses: ``∃≥2 x P(x)`` is ``∃x₀ ∃x₁ (P x₀ ∧ P x₁ ∧ x₀ ≠ x₁)``.
That the two are different is what the quantifier says, so this ``≠`` is the target's own identity
whatever ``native_equality`` says about the ``=`` / ``≠`` the caller wrote.
"""

import re

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Atom, Box, Cardinality, Constant, Count, Iff, Not, Number, Or, Quantifier, Variable,
)
from unicode_logic_kit.hol import (
    lean, to_isabelle_fol, to_isabelle_free, to_isabelle_msfol, to_thf_fol,
)
from unicode_logic_kit.hol.isabelle_modal import to_isabelle_modal
from unicode_logic_kit.hol.secondorder import to_isabelle_so

FOL = MSFLParser()
X, Y = Variable("x"), Variable("y")


def lemma(theory):
    return next(line for line in theory.splitlines() if line.startswith("lemma"))


def untyped_binders(text):
    r"""The binders of ``\<forall>`` / ``\<exists>`` and of a set ``{v. …}`` without a type."""
    return re.findall(r"(?:\\<(?:forall|exists)>\s*|\{)(\w+)\.", text)


# --------------------------------------------------------------------------- #
# Typed variables
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("source, statement", [
    # the two variables occur in identities only
    ("∀x ∀y (x = y)", r"(\<forall> x::i. (\<forall> y::i. (x = y)))"),
    ("∃x ∃y (x ≠ y)", r"(\<exists> x::i. (\<exists> y::i. (x \<noteq> y)))"),
    # a binder its body does not use: ``\<forall> x. a`` would range over any type at all
    ("∀x A", r"(\<forall> x::i. a)"),
])
def test_a_first_order_binder_carries_the_type_of_the_individuals(source, statement):
    assert f'lemma goal: "{statement}"' in to_isabelle_fol(FOL.parse(source), native_equality=True)


def test_a_free_variable_of_the_lemma_carries_its_type_at_every_occurrence():
    # x is bound on the left and free on the right: only the free occurrence has no binder
    formula = And(Quantifier("∀", X, Atom("=", (X, Y))), Atom("=", (X, Y)))
    assert lemma(to_isabelle_fol(formula, native_equality=True)) == (
        r'lemma goal: "((\<forall> x::i. (x = (y::i))) \<and> ((x::i) = (y::i)))"')


def test_the_free_logic_binder_carries_the_type_of_the_outer_domain():
    # ∀x (x = x), negative free logic: E!x → (D x ∧ D x ∧ x = x)
    text = lemma(to_isabelle_free(FOL.parse("∀x (x = x)")))
    assert r"(\<forall> x::e. ((existsBang x) \<longrightarrow>" in text
    assert not untyped_binders(text.split(r"\<Longrightarrow>")[1])


def test_a_free_variable_of_the_modal_lemma_is_an_entity():
    # □(z = u): no predicate and no binder says what z and u are
    assert lemma(to_isabelle_modal(Box(Atom("=", (Variable("z"), Variable("u")))))) == (
        r'lemma modal_goal: "\<lfloor> (mbox (\<lambda>_. (z::e) = (u::e))) \<rfloor>"')


def test_the_variable_of_a_counted_set_carries_its_type():
    # |{x : Rain}| = 2, a matrix that does not use x
    formula = Atom("=", (Cardinality(X, Atom("Rain", ())), Number(2)))
    assert lemma(to_isabelle_so(formula)) == 'lemma "((card {x::i. rain}) = 2)"'


@pytest.mark.parametrize("write", [
    lambda f: to_isabelle_fol(f, native_equality=True), to_isabelle_fol, to_isabelle_msfol, to_isabelle_free,
    to_isabelle_so,
], ids=["fol-native", "fol", "msfol", "free", "so"])
@pytest.mark.parametrize("source", [
    "∀x ∃y (x = y)", "∀x (P(x) → ∃y (R(x, y) ∧ x ≠ y))", "∃x (x = z)", "∀x ∀x (x = x)",
])
def test_no_writer_leaves_a_binder_without_a_type(write, source):
    statement = lemma(write(FOL.parse(source)))
    # the tie of the free-logic theory, ``\<forall>x. existsBang x ⟶ denotes x``, is about declared
    # predicates, which fix the type
    statement = statement.split(r"\<Longrightarrow>")[-1]
    assert untyped_binders(statement) == []


# --------------------------------------------------------------------------- #
# The identity of the witnesses of a counting quantifier
# --------------------------------------------------------------------------- #

P0, P1 = "( p @ X0 )", "( p @ X1 )"


def test_two_witnesses_are_two_things_in_every_classical_writer():
    # ∃≥2 x P(x) is ∃x0 ∃x1 ((P(x0) ∧ P(x1)) ∧ x0 ≠ x1); with fneq empty it would be false everywhere
    formula = Count("ge", Number(2), X, Atom("P", (X,)))
    thf, isabelle, text = to_thf_fol(formula), to_isabelle_fol(formula), lean.to_lean_fol(formula)
    assert f"( ? [X0: $i] : ( ? [X1: $i] : ( ( {P0} & {P1} ) & ( X0 != X1 ) ) ) )" in thf
    assert r"(((p x0) \<and> (p x1)) \<and> (x0 \<noteq> x1))" in isabelle
    assert "(((p x0) ∧ (p x1)) ∧ (x0 ≠ x1))" in text
    for output in (thf, isabelle, text):
        assert not re.search(r"(decl|consts|axiom) f?neq|thf\(fneq", output)


@pytest.mark.parametrize("comparison", ["ge", "le", "eq"])
@pytest.mark.parametrize("write", [to_thf_fol, to_isabelle_fol, lean.to_lean_fol],
                         ids=["thf", "isabelle", "lean"])
def test_the_flag_does_not_change_a_formula_without_an_equality(write, comparison):
    # docs/guide/higher-order.md: "a formula with no = / ≠ at all renders byte-identically either way"
    formula = Or(Count(comparison, Number(2), X, Atom("P", (X,))), Not(Atom("Q", (Constant("a"),))))
    assert write(formula) == write(formula, native_equality=True)


def test_an_equality_of_the_caller_stays_uninterpreted_next_to_a_counting_quantifier():
    # ∃≥2 x (x ≠ a) ∧ b = c: the caller's ≠ and = follow the flag, inside the counted matrix as well
    a, b, c = (Constant(name) for name in "abc")
    formula = And(Count("ge", Number(2), X, Atom("≠", (X, a))), Atom("=", (b, c)))
    default = to_isabelle_fol(formula)
    assert (r"(((fneq x0 a) \<and> (fneq x1 a)) \<and> (x0 \<noteq> x1))" in default
            and "(feq b c)" in default)
    native = to_isabelle_fol(formula, native_equality=True)
    assert (r"(((x0 \<noteq> a) \<and> (x1 \<noteq> a)) \<and> (x0 \<noteq> x1))" in native
            and "(b = c)" in native)
    assert "feq ::" not in native and "fneq ::" not in native


def test_at_most_one_is_written_with_the_identity_of_the_target():
    # ∃≤1 x P(x) is ¬∃≥2 x P(x); the biconditional with its first-order definition is a tautology
    # only when both sides speak of one identity
    formula = Iff(Count("le", Number(1), X, Atom("P", (X,))), Atom("Q", ()))
    text = to_isabelle_fol(formula)
    assert r"\<noteq>" in text or re.search(r"\((x\d?) = (x\d?)\)", text)
    assert "consts fneq" not in text and "consts feq" not in text
