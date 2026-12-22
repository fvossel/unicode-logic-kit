"""The Isabelle and the Lean runner: a build that ran out of time, and a verdict that is certified.

``subprocess.TimeoutExpired`` carries what the process had written. On POSIX these are bytes, or ``None``
for a stream on which nothing came, also for a process in text mode; on Windows they are text. The
runners read each stream on its own, so these tests give them every combination.
"""

import subprocess
import time
from functools import reduce

import pytest

from unicode_logic_kit.fol.nodes import And, Atom, Box, Diamond, Implies, Not
from unicode_logic_kit.hol import isabelle_runner, lean
from unicode_logic_kit.hol.isabelle_runner import (
    INVALID, BuildResult, IsabelleInstall, check_theory, isabelle_decide_modal,
)

ISABELLE = IsabelleInstall(home="X", is_windows=False, isabelle_exe="X/bin/isabelle")
LEAN = lean.LeanInstall(lean_exe="X/bin/lean", home="X/bin")

STREAMS = [
    (b"out", None, "out"), (None, b"err", "err"), (None, None, ""), (b"out", b"err", "outerr"),
    ("out", "err", "outerr"), ("out", None, "out"),
    (b"\xc3\xb6\xff", None, "\u00f6\ufffd"),     # an incomplete character does not end in an error
]


def silent_process(stdout, stderr):
    def run(argv, **options):
        raise subprocess.TimeoutExpired(argv, options["timeout"], output=stdout, stderr=stderr)
    return run


@pytest.mark.parametrize("stdout, stderr, text", STREAMS)
def test_a_timed_out_build_is_a_result_whatever_the_streams_are(monkeypatch, stdout, stderr, text):
    monkeypatch.setattr(subprocess, "run", silent_process(stdout, stderr))
    built = check_theory("theory T imports Main begin end", "T", install=ISABELLE, wall_timeout=5)
    checked = lean.check_theory("example : True := trivial", "T", install=LEAN, timeout=5)
    for result in (built, checked):
        assert (result.ok, result.exit_code) == (False, 124)
        assert result.output.startswith(text + "\n[runner] wall-clock timeout after 5")


def refuted_by_nitpick(theory_text, theory_name, **options):
    ok = "nitpick" in theory_text
    return BuildResult(ok=ok, exit_code=0 if ok else 1, output="", theory_name=theory_name,
                       session="S", elapsed=0.0)


def test_a_certified_refutation_does_not_wait_for_a_model_to_show(monkeypatch):
    # Four pairwise exclusive successors need four worlds: one for each letter that is true there while
    # the letter before it is false in a chain p, ¬p∧q, ¬p∧¬q∧r, ¬p∧¬q∧¬r∧s. Before four worlds
    # there are 2^9 relations with 2^12 valuations of three worlds that have none.
    monkeypatch.setattr(isabelle_runner, "check_theory", refuted_by_nitpick)
    p, q, r, s = (Atom(name, []) for name in "pqrs")
    chain = [p, And(Not(p), q), And(And(Not(p), Not(q)), r), And(And(And(Not(p), Not(q)), Not(r)), s)]
    formula = Not(reduce(And, [Diamond(part) for part in chain]))
    start = time.perf_counter()
    verdict = isabelle_decide_modal(formula, install=ISABELLE)
    assert time.perf_counter() - start < 10
    assert verdict.status == INVALID
    assert verdict.countermodel is None or "counter-model" in verdict.countermodel


def test_the_search_for_a_model_to_show_has_a_limit(monkeypatch):
    # the limit is the smaller one of its own and the refutation's
    from unicode_logic_kit.atp import modal_tableau
    limits = []
    monkeypatch.setattr(isabelle_runner, "check_theory", refuted_by_nitpick)
    monkeypatch.setattr(modal_tableau, "modal_countermodel",
                        lambda formula, frame, timeout: limits.append(timeout))
    p = Atom("p", [])
    for refute_timeout in (60, 2):
        verdict = isabelle_decide_modal(Implies(Box(p), p), install=ISABELLE,
                                        refute_timeout=refute_timeout)
        assert (verdict.status, verdict.countermodel) == (INVALID, None)
    assert limits == [5000, 2000]


@pytest.mark.parametrize("frame, relation", [("K", "{}"), ("T", "{0->0}"), ("S5", "{0->0}"), ("KD", "{0->0}")])
def test_the_model_shown_is_one_of_the_frame_class(frame, relation):
    # p is false in one world without p; r is not read, and the world sees itself where the class asks
    text = isabelle_runner._find_alethic_countermodel(Atom("p", []), frame)
    assert text == (f"Kripke counter-model (frame {frame}, 1 world(s)): worlds={{0}}, r={relation}, "
                    "valuation=[0:{-}]; formula is false at world 0")
