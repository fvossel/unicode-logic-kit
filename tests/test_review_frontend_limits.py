"""A time limit that the argument check accepts is one the timer can carry out.

A thread can wait ``threading.TIMEOUT_MAX`` seconds at most (about 49 days on Windows). A longer
limit, ``math.inf`` included, is a limit nobody lives to reach, so it means the same as no limit:
the answer comes back and nothing is raised, neither here nor in a timer thread.
"""

import math
import threading
import time

import pytest

from unicode_logic_kit import MSFLParser, is_tautology
from unicode_logic_kit._deadline import current_deadline, instant, run_until, time_limited

#: Longer than any platform's timer can wait: ``TIMEOUT_MAX`` is at most 2**63 nanoseconds,
#: which is 9.2e9 seconds, and these are 1e13 seconds, no end, and an int no float can hold.
UNREACHABLE = [pytest.param(10 ** 16, id="1e16"), math.inf, pytest.param(10 ** 400, id="1e400")]


@pytest.fixture
def thread_errors(monkeypatch):
    seen = []
    monkeypatch.setattr(threading, "excepthook", lambda args: seen.append(args.exc_type))
    return seen


@pytest.mark.parametrize("limit", UNREACHABLE)
def test_a_limit_beyond_the_timer_answers_without_an_error_in_any_thread(limit, thread_errors):
    # P ∨ ¬P is true under both valuations of P
    assert is_tautology(MSFLParser().parse("P ∨ ¬P"), timeout=limit) is True
    time.sleep(0.05)                     # a timer thread that fails does so at once
    assert thread_errors == []


@pytest.mark.parametrize("limit", UNREACHABLE)
def test_a_limit_beyond_the_timer_is_no_instant(limit):
    assert instant(limit) is None


def test_an_instant_beyond_the_timer_is_a_plain_call(thread_errors):
    far = time.perf_counter() + 2.0 * threading.TIMEOUT_MAX
    assert run_until(far, lambda: 7) == (True, 7)
    assert run_until(math.inf, lambda: 7) == (True, 7)
    time.sleep(0.05)
    assert thread_errors == []


@time_limited
def _deadline_seen():
    return current_deadline()


@time_limited
def _asks_inside(limit):
    return _deadline_seen(timeout=limit)


def test_a_limit_beyond_the_timer_does_not_lift_the_enclosing_one():
    # the enclosing 60 s stay in force inside; without them there is no limit to see
    seen = _asks_inside(math.inf, timeout=60_000)
    assert seen is not None and 0 < seen - time.perf_counter() <= 60
    assert _deadline_seen(timeout=math.inf) is None


@pytest.mark.parametrize("bad", [math.nan, 0, -1, -math.inf, True, "5"])
def test_what_is_no_positive_number_is_still_refused(bad):
    with pytest.raises(ValueError, match="positive number of milliseconds"):
        is_tautology(MSFLParser().parse("P"), timeout=bad)
