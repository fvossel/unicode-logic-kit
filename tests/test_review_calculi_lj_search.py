"""The G4ip search tries every rule that is not invertible before it denies a sequent.

A backward search may commit only to an invertible rule. In a saturated sequent the choices are
∨R1, ∨R2 and →→L once per nested implication, and "not provable" is right only after all of them
have failed.
"""

import random

import pytest

from unicode_logic_kit import api
from unicode_logic_kit.atp.lj import int_decide, int_prove
from unicode_logic_kit.fol.nodes import And, Atom, Iff, Implies, Not, Or, Xor
from unicode_logic_kit.semantics.intuitionistic import int_valid

A, B, P, Q, S = (Atom(n, ()) for n in "ABPQS")
P_OR_Q = Or(P, Q)


# Each hypothesis is an implication whose antecedent is itself a provable (or available)
# implication, so →L gives P ∨ Q, while neither P nor Q follows on its own: read every other
# letter as true and exactly one of P, Q as true to refute the other one.
@pytest.mark.parametrize("premises", [
    [Implies(Implies(A, A), P_OR_Q)],                               # ⊢ A→A
    [Implies(Implies(A, Implies(B, A)), P_OR_Q)],                   # ⊢ A→(B→A)
    [Implies(Not(A), P_OR_Q), Not(A)],                              # ¬A is a hypothesis
    [Implies(Implies(A, B), P_OR_Q), B],                            # B ⊢ A→B
    [Implies(Implies(A, A), Implies(Implies(B, B), P_OR_Q))],       # twice in a row
    [Implies(Implies(P, S), P_OR_Q), Implies(P, S)],                # a disjunct inside the antecedent
], ids=lambda ps: " , ".join(p.to_unicode_str() for p in ps))
def test_a_disjunctive_goal_is_reached_through_a_nested_implication(premises):
    assert int_prove(premises, P_OR_Q)
    # the control: neither disjunct alone follows
    assert not int_prove(premises, P)
    assert not int_prove(premises, Q)


def test_the_identity_and_modus_ponens_on_every_public_route():
    """X → X and ((¬A→(P∨Q)) ∧ ¬A) → (P∨Q) are theorems of minimal logic already."""
    x = Implies(Implies(A, A), P_OR_Q)
    for theorem in (Implies(x, x), Implies(And(Implies(Not(A), P_OR_Q), Not(A)), P_OR_Q)):
        assert int_decide(theorem)
        assert int_valid(theorem)
        assert api.prove(theorem, logic="intuitionistic").status == "proved"


def test_the_disjunction_property_still_refuses_the_classical_disjunctions():
    """⊢ X ∨ Y holds only if ⊢ X or ⊢ Y does, so none of these is a theorem."""
    for f in (Or(P, Not(P)), Or(Implies(P, Q), Implies(Q, P)), Or(Not(P), Not(Not(P)))):
        assert not int_decide(f)
    # ... and with a hypothesis that does not help: (A→B)→(P∨Q) without A→B
    assert not int_prove([Implies(Implies(A, B), P_OR_Q)], P_OR_Q)


def _random_formula(rng, depth):
    if depth == 0 or rng.random() < 0.15:
        return rng.choice((A, B, P))
    cls = rng.choice((Not, And, Or, Or, Implies, Implies, Iff, Xor))
    if cls is Not:
        return Not(_random_formula(rng, depth - 1))
    return cls(_random_formula(rng, depth - 1), _random_formula(rng, depth - 1))


def test_every_instance_of_an_intuitionistic_scheme_is_proved():
    """For ANY X and Y: X → X, and X with X → Y gives Y. The search sees only the instance."""
    rng = random.Random(7)
    for _ in range(150):
        x, y = _random_formula(rng, 3), _random_formula(rng, 2)
        assert int_prove([x], x), x.to_unicode_str()
        assert int_prove([And(x, Implies(x, y))], y), (x.to_unicode_str(), y.to_unicode_str())
        assert int_prove([], Implies(Implies(Or(x, Not(x)), y), Not(Not(y))))
