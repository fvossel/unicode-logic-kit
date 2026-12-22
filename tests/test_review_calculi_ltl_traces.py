"""A formula is evaluated on the whole of an eventually periodic trace, however long, and an unknown names its cause."""

import itertools

import pytest

from unicode_logic_kit.atp import ltl_tableau as lt
from unicode_logic_kit.atp.ltl_tableau import (
    LTLTrace, LtlTableauBackend, ltl_countermodel, ltl_decide, ltl_trace_satisfies,
)
from unicode_logic_kit.fol.nodes import (
    Always, And, Atom, Eventually, Historically, Implies, Next, Not, Once, Previous, Since, Until,
)

P, Q = Atom("P", ()), Atom("Q", ())
ON, OFF = frozenset({"P"}), frozenset()


@pytest.mark.parametrize("length", [1, 199, 200, 201, 250, 700])
def test_the_look_ahead_reaches_the_end_of_the_prefix_and_of_the_cycle(length):
    # P at 0 .. length - 1 and never afterwards
    ends = LTLTrace(prefix=(ON,) * length, cycle=(OFF,))
    assert ltl_trace_satisfies(P, ends, length - 1) and not ltl_trace_satisfies(P, ends, length)
    assert ltl_trace_satisfies(Always(P), ends, 0) is False
    assert ltl_trace_satisfies(Eventually(Not(P)), ends, 0) is True
    assert ltl_trace_satisfies(Until(P, Not(P)), ends, 0) is True
    # P at every place of the cycle but the last one
    gap = LTLTrace(prefix=(), cycle=(ON,) * length + (OFF,))
    assert ltl_trace_satisfies(Always(P), gap, 0) is False
    assert ltl_trace_satisfies(Always(Eventually(Not(P))), gap, 0) is True
    assert ltl_trace_satisfies(Until(P, Not(P)), gap, 3 * (length + 1)) is True


def test_past_operators_inside_future_ones_settle_a_turn_later():
    # P only at position 0, then the cycle (Q, nothing): positions 1, 3, 5, … carry Q
    trace = LTLTrace(prefix=(ON,), cycle=(frozenset({"Q"}), OFF))
    assert ltl_trace_satisfies(Always(Once(P)), trace, 0) is True
    assert ltl_trace_satisfies(Always(Eventually(Previous(Q))), trace, 0) is True
    # H Q fails at 0 already, so it holds nowhere
    assert ltl_trace_satisfies(Eventually(Historically(Q)), trace, 0) is False
    # O(Q ∧ Y O Q): two Q positions so far. True from position 3 on, false at 2
    twice = Once(And(Q, Previous(Once(Q))))
    # Y is true at 0 (no predecessor) but Q is not, so position 0 does not count
    assert [ltl_trace_satisfies(twice, trace, i) for i in range(6)] == [False] * 3 + [True] * 3
    assert ltl_trace_satisfies(Eventually(Always(twice)), trace, 0) is True
    thrice = Once(And(Q, Previous(twice)))
    assert [ltl_trace_satisfies(thrice, trace, i) for i in range(8)] == [False] * 5 + [True] * 3
    assert ltl_trace_satisfies(Always(Not(thrice)), trace, 0) is False


def test_the_exact_values_agree_with_the_defining_clauses_on_a_long_unrolling():
    # The clauses with every "for all / some later position" cut off after 24 positions: two letters, a
    # prefix of at most 1 and a cycle of at most 2 settle within 1 + 3 * 2 positions at past depth 2.
    def clause(node, i):
        if isinstance(node, Atom):
            return node.predicate in trace.at(i)
        if isinstance(node, Not):
            return not clause(node.formula, i)
        if isinstance(node, Until):
            return any(clause(node.right, m) and all(clause(node.left, j) for j in range(i, m))
                       for m in range(i, i + 24))
        if isinstance(node, Since):
            return any(clause(node.right, m) and all(clause(node.left, j) for j in range(m + 1, i + 1))
                       for m in range(i + 1))
        if isinstance(node, Next):
            return clause(node.formula, i + 1)
        if isinstance(node, Previous):
            return i == 0 or clause(node.formula, i - 1)
        later = range(i, i + 24) if isinstance(node, (Always, Eventually)) else range(i + 1)
        values = (clause(node.formula, m) for m in later)
        return all(values) if isinstance(node, (Always, Historically)) else any(values)

    letters = (OFF, ON, frozenset({"Q"}))
    formulas = [Always(Since(Q, P)), Eventually(Historically(P)), Until(Previous(P), Since(P, Q)),
                Always(Eventually(Previous(Previous(Q)))), Next(Since(Not(Q), P)), Until(P, Once(Q))]
    for prefix in ((), (ON,), (frozenset({"Q"}),)):
        for cycle in itertools.product(letters, repeat=2):
            trace = LTLTrace(prefix=prefix, cycle=cycle)
            for formula in formulas:
                for i in (0, 1, 4):
                    assert ltl_trace_satisfies(formula, trace, i) == clause(formula, i), (
                        formula.to_unicode_str(), trace, i)


def test_a_countermodel_with_a_long_cycle_is_released():
    # ¬G F (P0 ∧ … ∧ P7) is refuted by the trace on which all eight letters are always true. The search
    # finds a trace that walks through its whole component, 256 positions.
    conjunction = Atom("P0", ())
    for i in range(1, 8):
        conjunction = And(conjunction, Atom(f"P{i}", ()))
    formula = Not(Always(Eventually(conjunction)))
    everything = LTLTrace(prefix=(), cycle=(frozenset(f"P{i}" for i in range(8)),))
    assert ltl_trace_satisfies(formula, everything) is False
    assert ltl_decide(formula) == "invalid"
    trace = ltl_countermodel(formula)
    assert len(trace.cycle) > 200 and ltl_trace_satisfies(formula, trace) is False


def test_the_backend_names_what_ended_the_search(monkeypatch):
    backend = LtlTableauBackend()
    formula = Implies(P, Next(P))
    assert backend.decide(formula).status == "refuted"
    bound = backend.decide(formula, max_atoms=1)
    assert (bound.status, bound.reason) == ("unknown", "bound_hit") and "max_atoms=1" in bound.detail
    clock = backend.decide(formula, timeout=-1)
    assert (clock.status, clock.reason) == ("unknown", "timeout")
    # a trace that is no countermodel (here: P everywhere) is reported as that, not as a bound
    monkeypatch.setattr(lt, "_decide", lambda *args: ("sat", LTLTrace(prefix=(), cycle=(ON,))))
    wrong = backend.decide(formula)
    assert (wrong.status, wrong.reason) == ("unknown", "incomplete") and "max_atoms" not in wrong.detail


def test_a_position_outside_the_word_is_refused():
    finite = LTLTrace(prefix=(ON,), cycle=())
    with pytest.raises(ValueError):
        ltl_trace_satisfies(P, finite, 1)
    with pytest.raises(ValueError):
        ltl_trace_satisfies(P, finite, -1)
    # what a future operator says there depends on positions the word does not have
    assert ltl_trace_satisfies(Historically(P), finite, 0) is True
    for formula in (Next(P), Always(P), Eventually(P), Until(P, Q)):
        with pytest.raises(ValueError):
            ltl_trace_satisfies(formula, finite, 0)
