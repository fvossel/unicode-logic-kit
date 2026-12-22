"""The modal tableau ends on every named system, and a blocked world sees its blocker's successors.

On a transitive or euclidean relation a box reaches worlds at any distance, so both rules that create
worlds (the diamond and the seriality rule) can go on for ever unless they ask whether an earlier world
already answers what the new one would be created for. And the model that is read off has to say so: the
world that was given no successor of its own sees those of the earlier world.
"""

import time

import pytest

from unicode_logic_kit.atp import modal_tableau as mt
from unicode_logic_kit.atp.kripke_enum import modal_enum_search
from unicode_logic_kit.fol.frames import holds_on_finite_frame, resolve_frame
from unicode_logic_kit.fol.nodes import (
    And, Atom, Box, CommonKnowledge, Constant, Diamond, Iff, Implies, Knows, Not, Obligatory, Permitted,
)
from unicode_logic_kit.semantics.kripke import KripkeModel, satisfies_modal

P, Q = Atom("P", ()), Atom("Q", ())

# Each formula with a countermodel found by hand (worlds, edges, worlds where P holds; world 0 falsifies).
INVALID = [
    # □□P holds at 0 because only 1 is reachable in two steps, and P fails at 0
    ("KD4", Implies(Box(Box(P)), P), [(0, 1), (1, 1)], {1}),
    ("KD4", Not(Box(Box(P))), [(0, 0)], {0}),
    ("KD4", Not(Box(P)), [(0, 0)], {0}),
    ("KD4", Implies(Box(Diamond(P)), Diamond(Box(P))), [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)], {1}),
    # one reflexive world without P: ◇P fails, so □◇P fails
    ("K5", Box(Diamond(Box(Diamond(P)))), [(0, 0)], set()),
    ("K5", Implies(Diamond(P), Box(P)), [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)], {1}),
    ("KD5", Diamond(Not(Box(Diamond(P)))), [(0, 0)], {0}),
    ("KD5", Implies(Box(P), P), [(0, 1), (1, 1)], {1}),
    # one reflexive world with P: ◇P and □◇P hold; on K4 a chain of new worlds never ends
    ("K4", Not(And(Diamond(P), Box(Diamond(P)))), [(0, 0)], {0}),
    ("K4", Not(And(Diamond(P), Box(Diamond(Not(P))))), [(0, 0), (0, 1), (1, 0), (1, 1)], {0}),
    # two worlds that see each other and themselves, P at one of them
    ("S4", Not(And(Box(Diamond(P)), Box(Diamond(Not(P))))), [(0, 0), (0, 1), (1, 0), (1, 1)], {0}),
    ("S4", Implies(Box(Diamond(P)), Diamond(Box(P))), [(0, 0), (0, 1), (1, 0), (1, 1)], {0}),
]


@pytest.mark.parametrize("frame, formula, edges, holds_p", INVALID,
                         ids=[f"{f} {g.to_unicode_str()}" for f, g, _e, _p in INVALID])
def test_a_formula_with_a_small_countermodel_is_invalid_with_the_default_bounds(
        frame, formula, edges, holds_p):
    worlds = {0} | {w for edge in edges for w in edge}
    by_hand = KripkeModel(worlds=worlds, relations={"alethic": set(edges)},
                          valuation={w: ({"P"} if w in holds_p else set()) for w in worlds})
    assert not satisfies_modal(formula, by_hand, 0)
    assert all(holds_on_finite_frame(c, frozenset(edges), len(worlds)) for c in resolve_frame(frame))

    start = time.perf_counter()
    assert mt.modal_decide(formula, frame=frame) == "invalid"
    assert time.perf_counter() - start < 5.0                 # it used to build up to 400 worlds
    model = mt.modal_countermodel(formula, frame=frame)
    assert not satisfies_modal(formula, model, 0)
    order = {w: i for i, w in enumerate(sorted(model.worlds))}
    found = frozenset((order[a], order[b]) for a, b in model.relations["alethic"])
    assert all(holds_on_finite_frame(c, found, len(order)) for c in resolve_frame(frame))


VALID = [
    # seriality: some successor of a successor satisfies P, and by transitivity it is a successor
    ("KD4", Implies(Box(Box(P)), Diamond(P))),
    ("KD4", Implies(Box(P), Box(Diamond(P)))),
    # euclidean: a P-successor of 0 is seen by every successor of 0
    ("K5", Implies(Diamond(P), Box(Diamond(P)))),
    ("KD5", Implies(Box(P), Diamond(P))),
    ("KD5", Implies(Diamond(Box(P)), Box(P))),
    ("K4", Implies(Diamond(Diamond(P)), Diamond(P))),
    ("S4", Implies(Box(Diamond(Box(Diamond(P)))), Box(Diamond(P)))),
    ("S5", Implies(Diamond(Box(P)), P)),
]


@pytest.mark.parametrize("frame, formula", VALID, ids=[f"{f} {g.to_unicode_str()}" for f, g in VALID])
def test_a_theorem_of_the_system_still_closes(frame, formula):
    assert mt.modal_decide(formula, frame=frame) == "valid"
    assert modal_enum_search(formula, frame=frame, max_worlds=2).model is None


@pytest.mark.parametrize("systems, box, diamond", [
    ({"epistemic": "S4"}, lambda f: Knows(Constant("a"), f), lambda f: Not(Knows(Constant("a"), Not(f)))),
    ({"epistemic": "KD4"}, lambda f: Knows(Constant("a"), f), lambda f: Not(Knows(Constant("a"), Not(f)))),
    ({"deontic": "KD4"}, Obligatory, Permitted),
    ({"deontic": "KD5"}, Obligatory, Permitted),
])
def test_the_other_families_are_blocked_like_the_alethic_one(systems, box, diamond):
    # box(diamond P) ∧ box(diamond ¬P) holds in the two worlds that see each other and themselves
    formula = Not(And(box(diamond(P)), box(diamond(Not(P)))))
    assert mt.modal_decide(formula, systems=systems) == "invalid"


def test_the_label_that_blocked_a_world_is_read_again_when_it_grows():
    # S4: □◇P ∧ □◇Q ∧ □¬(P ∧ Q). P-worlds and Q-worlds alternate for ever; two worlds that see each
    # other (one with P, one with Q) and themselves are a model.
    formula = Not(And(And(Box(Diamond(P)), Box(Diamond(Q))), Box(Not(And(P, Q)))))
    assert mt.modal_decide(formula, frame="S4") == "invalid"
    # with □(P ↔ Q) in place of the last conjunct as well there is none: the P-world would be a Q-world
    both = And(And(And(Box(Diamond(P)), Box(Diamond(Q))), Box(Not(And(P, Q)))), Box(Iff(P, Q)))
    assert mt.modal_decide(Not(both), frame="S4") == "valid"


def test_the_cause_of_an_unknown_is_told_apart():
    many = And(Diamond(P), Diamond(Not(P)))
    assert mt._decide_with_cause(Not(many), frame="K") == ("invalid", None)
    assert mt._decide_with_cause(Not(many), frame="K", max_worlds=1) == ("unknown", "budget")
    assert mt._decide_with_cause(Not(many), frame="K", max_steps=1) == ("unknown", "budget")
    # P → C_{a} P fails in two worlds, 0 → 1 with P at 0 only. The tableau has no rule for a negated
    # C, so its open branch is the one world 0 without successors, where C_{a} P holds: no bound was
    # hit, and none would help.
    assert mt._decide_with_cause(Implies(P, CommonKnowledge((Constant("a"),), P))) == ("unknown", "model")


@pytest.mark.parametrize("frame", ["K4", "K5", "KD4", "KD5", "K45", "KD45", "S4", "S5"])
def test_small_formulas_are_decided_as_the_enumeration_of_models_decides_them(frame):
    # every formula M1 M2 lit → M3 lit' over one letter; with one letter and modal depth two a
    # refutable one has a countermodel of at most three worlds
    modalities = (Box, Diamond)
    for outer in modalities:
        for inner in modalities:
            for last in modalities:
                for goal in (last(P), P, last(Not(P))):
                    formula = Implies(outer(inner(P)), goal)
                    expected = modal_enum_search(formula, frame=frame, max_worlds=3).model
                    answer = mt.modal_decide(formula, frame=frame)
                    assert answer == ("valid" if expected is None else "invalid"), formula.to_unicode_str()
