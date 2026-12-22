"""The two proof texts every Isabelle route of the kit asks with: a battery and a Nitpick call."""

from typing import Iterable

__all__ = ["battery", "nitpick"]


def battery(methods: Iterable[str]) -> str:
    """``by ((m1; fail) | (m2; fail) | …)``: the first of ``methods`` that CLOSES the goal.

    ``m1 | m2`` goes on to ``m2`` only when ``m1`` fails, and a method like ``auto`` does not fail
    when it merely rewrites the goal: every method after it would never be tried, and ``by`` would
    fail on what it left. ``; fail`` applies ``fail`` to each subgoal that is left, so a method
    counts only when it leaves none.
    """
    return "by (" + " | ".join(f"({method}; fail)" for method in methods) + ")"


def nitpick(type_name: str, card: str, timeout: int) -> str:
    """A Nitpick call that lets the theory build iff it finds a genuine counter-model with ``card``
    elements in ``type_name``.

    ``user_axioms = true`` hands Nitpick every axiom of the theory. By default it selects some by
    the constants of the goal, and a counter-model that was checked against a selection is reported
    as ``quasi_genuine``, which is no refutation.
    """
    return (f"nitpick[card {type_name} = {card}, timeout = {int(timeout)}, user_axioms = true, "
            "expect = genuine]\n  oops")
