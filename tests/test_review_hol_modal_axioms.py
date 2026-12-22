r"""The axioms and the goal of the modal HOL problems say what the kit's modal semantics says.

* An axiom of an Isabelle theory names declared relations only. A name that no ``consts`` declares is a
  VARIABLE of the axiom: ``existsAt x w ⟹ r w v ⟹ existsAt x v`` without ``consts r`` holds for every
  ``r``, the total relation included, and that is constant domains.
* A free variable is a parameter that exists at the world of evaluation, so ``∃x (x = z)`` is valid for a
  free ``z`` under every domain regime (:mod:`unicode_logic_kit.fol.qml`).
* ``temporal_closure=True`` makes the henceforth relation the reflexive-transitive closure of the one-step
  relation wherever both occur.
* ``systems=`` selects a logic, so a family or system that does not exist is refused.
* A binder and its occurrences have one name, and a binder of the writer has a name no variable of the
  formula has.
"""

import re

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import (
    Always, And, At, Atom, Box, Constant, Implies, Knows, Next, Nominal, Obligatory, Quantifier,
    Since, Until, Variable,
)
from unicode_logic_kit.fol.qml import to_thf_modal
from unicode_logic_kit.hol import to_isabelle_ho_modal, to_thf_ho_modal
from unicode_logic_kit.hol.ho_modal import HoAxiom, HoGoal, isabelle_ho_modal_theory
from unicode_logic_kit.hol.isabelle_modal import modal_axiom_names, to_isabelle_modal
from unicode_logic_kit.hol.thf_modal import thf_full_frame_axioms, to_thf_modal_full

MODAL = MSFLParser(modal=True)
X, Z = Variable("x"), Variable("z")
ANN = Constant("ann")
ACTUALIST = ("varying", "increasing", "cumulative", "decreasing")


def P(*terms):
    return Atom("P", terms)


def goal(text):
    return next(line for line in text.splitlines()
                if line.startswith(("lemma", "theorem", "thf(goal")))


# --------------------------------------------------------------------------- #
# An axiom names what the theory declares
# --------------------------------------------------------------------------- #

RELATIONS = {"r", "rk", "rb", "rs", "rw", "d", "t", "n", "existsAt"}

FORMULAS = {
    "epistemic": Implies(Quantifier("∀", X, Knows(ANN, P(X))), Knows(ANN, Quantifier("∀", X, P(X)))),
    "deontic": Implies(Quantifier("∀", X, Obligatory(P(X))), Obligatory(Quantifier("∀", X, P(X)))),
    "temporal": Implies(Quantifier("∀", X, Always(P(X))), Always(Next(Quantifier("∀", X, P(X))))),
    "alethic": Implies(Quantifier("∀", X, Box(P(X))), Box(Quantifier("∀", X, P(X)))),
    "no modality": Quantifier("∀", X, P(X)),
}


@pytest.mark.parametrize("mode", ACTUALIST + ("constant",))
@pytest.mark.parametrize("name", sorted(FORMULAS))
def test_an_axiom_names_only_relations_the_theory_declares(name, mode):
    theory = to_isabelle_modal(FORMULAS[name], mode=mode)
    declared = set(re.findall(r"^(?:consts|definition) (\w+) ::", theory, re.M))
    used = {word for line in theory.splitlines() if line.startswith("axiomatization")
            for word in re.findall(r"\w+", line.split(":", 1)[1])} & RELATIONS
    assert used <= declared


def test_monotone_domains_are_stated_along_the_alethic_relation_only():
    # ∀x K_ann P(x) → K_ann ∀x P(x) under growing domains is not valid: at world 0 only a exists, at the
    # epistemic successor 1 also b, and P holds of a only. Without □ no axiom may tie the domains.
    assert modal_axiom_names(FORMULAS["epistemic"], mode="increasing") == ["nonempty_dom"]
    assert modal_axiom_names(FORMULAS["epistemic"], mode="decreasing") == ["nonempty_dom"]
    assert modal_axiom_names(FORMULAS["alethic"], mode="increasing") == ["nonempty_dom", "cumul_dom"]
    assert modal_axiom_names(FORMULAS["alethic"], mode="decreasing") == ["nonempty_dom", "decr_dom"]


# --------------------------------------------------------------------------- #
# A free variable exists at the world of evaluation
# --------------------------------------------------------------------------- #

#: ∃x (x = z) for the parameter z
WITNESS = Quantifier("∃", X, Atom("=", (X, Z)))


@pytest.mark.parametrize("mode", ACTUALIST)
def test_the_goal_assumes_that_its_free_variable_exists(mode):
    # existsAt z w ⟶ (∃x. existsAt x w ∧ x = z), which x := z proves
    assert goal(to_isabelle_modal(WITNESS, mode=mode)) == (
        r'lemma modal_goal: "\<lfloor> (mimp (existsAt (z::e)) (mexists (\<lambda>x. (\<lambda>_. x = (z::e))))) '
        r'\<rfloor>"')
    assert goal(to_isabelle_ho_modal(WITNESS, mode=mode)) == (
        r'theorem goal: "mvalid (mimp (existsAt z) (mexists (\<lambda>x::i. (\<lambda>_. x = z))))"')
    assert goal(to_thf_ho_modal(WITNESS, mode=mode)) == (
        "thf(goal, conjecture, ( mvalid @ ( mimp @ ( existsat @ z ) @ ( ^ [W0: mu] : ( ? [X_V: $i] : "
        "( ( existsat @ X_V @ W0 ) & ( ( meq @ X_V @ z ) @ W0 ) ) ) ) ) )).")


@pytest.mark.parametrize("write", [to_isabelle_modal, to_isabelle_ho_modal, to_thf_ho_modal])
def test_nothing_is_assumed_where_nothing_can_fail_to_exist(write):
    assert not re.search("existsat", write(WITNESS, mode="constant").split("goal")[-1], re.I)
    # a constant may name an individual outside the domain of a world: it is not guarded
    constant = Quantifier("∃", X, Atom("=", (X, Constant("c"))))
    assert not re.search(r"existsat (@ )?c\b", write(constant, mode="varying"), re.I)
    # without a quantifier nothing reads the domains, and existsAt is not declared
    assert not re.search("existsat", write(Box(P(Z)), mode="varying").split("goal")[-1], re.I)


def test_a_parameter_of_an_axiom_exists_for_every_goal_and_each_goal_is_guarded_by_itself():
    # the axiom speaks about z; the first goal about u, the second about neither
    theory = isabelle_ho_modal_theory(
        "T", [HoAxiom("A", Quantifier("∀", X, Atom("R", (X, Z))))],
        [HoGoal("g1", P(Variable("u"))), HoGoal("g2", P(ANN)), HoGoal("g3", statement="False")],
        mode="varying")
    assert 'theorem g1: "mvalid (mimp (existsAt u) (mimp (existsAt z) (P u)))"' in theory
    assert 'theorem g2: "mvalid (mimp (existsAt z) (P ann))"' in theory
    assert 'theorem g3: "False"' in theory
    assert r'axiomatization where A: "mvalid (mforall (\<lambda>x::i. (R_2 x z)))"' in theory


# --------------------------------------------------------------------------- #
# The henceforth relation is the closure of the one-step relation
# --------------------------------------------------------------------------- #

#: (p ∧ G(p → Xp)) → Gp. With no step and t = {(0,0), (1,0), (1,1)}, p true at 1 only, it fails at world
#: 1, although t is reflexive, transitive and contains the (empty) step relation: t must be no larger
#: than the closure.
INDUCTION = Implies(And(P(), Always(Implies(P(), Next(P())))), Always(P()))


def _closed(t, step, worlds):
    """``t ⊆ step**`` read off the THF axiom: v lies in every set that holds w and is closed under step."""
    subsets = [frozenset(w for w in worlds if mask >> w & 1) for mask in range(1 << len(worlds))]
    return all(v in s for w, v in t for s in subsets
               if w in s and all(b in s for a, b in step if a in s))


def test_the_impredicative_axiom_excludes_the_countermodel_of_temporal_induction():
    worlds = (0, 1)
    assert not _closed({(0, 0), (1, 0), (1, 1)}, set(), worlds)
    assert _closed({(0, 0), (1, 1)}, set(), worlds)
    assert _closed({(0, 0), (1, 0), (1, 1)}, {(1, 0)}, worlds)


CLOSURE = ("thf(t_in_tnext_star, axiom, ( ! [W: mu, V: mu] : ( ( t @ W @ V ) => ( ! [S: mu > $o] : "
           "( ( ( S @ W ) & ( ! [X: mu, Y: mu] : ( ( ( S @ X ) & ( tnext @ X @ Y ) ) => ( S @ Y ) ) ) ) "
           "=> ( S @ V ) ) ) ) )).")


@pytest.mark.parametrize("formula", [
    INDUCTION, Always(Until(P(), Atom("Q", ()))), Always(Since(P(), Atom("Q", ()))),
], ids=["next", "until", "since"])
def test_every_modal_writer_pins_the_henceforth_relation(formula):
    assert (r'axiomatization where t_in_nstar: "t w v \<Longrightarrow> rtranclp n w v"'
            in to_isabelle_modal(formula))
    assert (r'axiomatization where Rt_in_Rnstar: "\<forall>w v. Rt w v \<longrightarrow> rtranclp Rn w v"'
            in to_isabelle_ho_modal(formula))
    assert CLOSURE in to_thf_modal_full(formula) and CLOSURE in to_thf_ho_modal(formula)


def test_the_closure_is_stated_only_when_asked_for_and_needed():
    for write in (to_thf_modal_full, to_thf_ho_modal):
        assert CLOSURE not in write(INDUCTION, temporal_closure=False)
        assert CLOSURE not in write(Always(P())) and CLOSURE not in write(Next(P()))
    assert "Rt_in_Rnstar" not in to_isabelle_ho_modal(INDUCTION, temporal_closure=False)
    assert CLOSURE in thf_full_frame_axioms() and CLOSURE not in thf_full_frame_axioms(temporal_closure=False)


# --------------------------------------------------------------------------- #
# systems= is checked whole
# --------------------------------------------------------------------------- #

KNOWN = Knows(ANN, P())


@pytest.mark.parametrize("call", [
    lambda s: to_isabelle_modal(KNOWN, systems=s), lambda s: to_thf_modal_full(KNOWN, systems=s),
    lambda s: to_isabelle_ho_modal(KNOWN, systems=s), lambda s: to_thf_ho_modal(KNOWN, systems=s),
    lambda s: thf_full_frame_axioms(systems=s), lambda s: modal_axiom_names(KNOWN, systems=s),
], ids=["isabelle", "thf", "isabelle-ho", "thf-ho", "thf-axioms", "names"])
def test_an_unknown_family_or_system_is_refused_by_every_writer(call):
    with pytest.raises(ValueError, match="unknown systems= family.*epistemc"):
        call({"epistemc": "T"})
    with pytest.raises(ValueError, match="unknown system 'S6' for epistemic"):
        call({"epistemic": "S6"})
    call({"epistemic": "T"})


@pytest.mark.parametrize("write", [to_isabelle_modal, to_thf_modal_full])
def test_an_unknown_system_is_refused_for_a_family_the_formula_does_not_use(write):
    with pytest.raises(ValueError, match="unknown system 'S6' for doxastic"):
        write(KNOWN, systems={"doxastic": "S6"})


# --------------------------------------------------------------------------- #
# THF binders
# --------------------------------------------------------------------------- #

def test_a_binder_and_its_occurrences_have_one_token():
    # ä is U+00E4; x and X have one upper-case token, so the inner one is numbered
    umlaut = Quantifier("∀", Variable("ä"), Box(P(Variable("ä"))))
    assert goal(to_thf_modal_full(umlaut)) == (
        "thf(goal, conjecture, ( mvalid @ ( mforall @ ( ^ [U00E4: $i] : ( mbox @ ( p @ U00E4 ) ) ) ) )).")
    nested = Quantifier("∀", X, Quantifier("∃", Variable("X"), P(X, Variable("X"))))
    assert goal(to_thf_modal_full(nested)) == (
        "thf(goal, conjecture, ( mvalid @ ( mforall @ ( ^ [X: $i] : ( mexists @ ( ^ [X_2: $i] : "
        "( p @ X @ X_2 ) ) ) ) ) )).")
    # the two THF writers emit one conjecture on the alethic fragment
    for formula in (umlaut, nested):
        assert goal(to_thf_modal_full(formula)) == goal(to_thf_modal(formula))


@pytest.mark.parametrize("names, world", [(("w",), "W_2"), (("W",), "W_2"), (("x",), "W"),
                                          (("w", "W_2"), "W_3"), (("w_2",), "W")])
def test_the_world_binder_of_at_captures_no_object_variable(names, world):
    # ∀v… @i P(v…): the argument of p is the individual that mforall binds
    body = At(Nominal("i"), P(*(Variable(name) for name in names)))
    for name in reversed(names):
        body = Quantifier("∀", Variable(name), body)
    text = goal(to_thf_modal_full(body))
    assert f"( ^ [{world}: mu] : ( ( p @ {' @ '.join(name.upper() for name in names)} ) @ nom_i ) )" in text
    assert text.count(f"[{world}: ") == 1


def test_a_free_variable_named_like_the_world_binder_is_not_captured():
    # @i P(w): w is bound in front of the conjecture as an individual
    text = goal(to_thf_modal_full(At(Nominal("i"), P(Variable("w")))))
    assert "! [W: $i] : ( mvalid @ ( ^ [W_2: mu] : ( ( p @ W ) @ nom_i ) ) )" in text
