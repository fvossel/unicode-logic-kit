"""A wall-clock limit shared by the kit's in-house searches.

Every in-house search (the classical and the labelled tableaux, resolution, the finite model
finder, the Kripke enumerator, the LTL tableau) takes its limit in milliseconds and turns it into
one instant on the ``time.perf_counter()`` clock when the call starts. This module holds the
things they share.

* :class:`DeadlineReached` is what a search raises from deep inside its own loops to unwind to its
  entry point, which answers "no answer within the limit". It is raised by the search itself, at
  a place the search chose.

* :func:`time_limited` gives a search that has no limit of its own a keyword-only ``timeout``
  (milliseconds). Its answer is a ``bool``, a model or ``None``, a list: no value of it means
  "not decided", so a search cut off at its limit raises :class:`SearchTimeout` instead of
  returning a value it never reached. Every public search of the kit has a time limit, either
  its own or this one; ``tests/test_time_limits.py`` holds the kit to that.

* :func:`run_until` runs a function that has no loop of its own to put a check in: it is the
  normal-form conversion that precedes a resolution search, or a routine of another module that
  the search only calls. It ends the call at the deadline by raising an exception in the calling
  thread (``PyThreadState_SetAsyncExc``), which Python delivers at the next bytecode, so a
  conversion that blows up exponentially is cut off within a few milliseconds of the deadline
  and costs nothing before it. A call into C code (a long ``itertools`` step, a solver) is not
  interrupted until it returns, and a function must be safe to abandon half-way: it may build
  data of its own but must not leave a shared structure half-written. The function runs in a
  copy of the context, so a context variable it had set when it was cut off (between ``set``
  and the ``try`` that resets it there is an instant, too) is set for nobody else.

**When the interruption can arrive.** An asynchronous exception is delivered at whatever
bytecode the thread executes next, so the helper decides, for every instant of a call, whether
the timer may post one and where it would land.

* Before the call arms the timer nothing can be posted: the timer thread is started in a state
  in which it only notes that it ran out, and a call whose timer ran out first gives up without
  running the function.
* From the moment the call arms the timer until its own clean-up has withdrawn what the timer
  may have left, every bytecode of the thread lies inside the one ``try`` statement that catches
  this call's own exception class: the function, the instants between its return and the
  clean-up, and the clean-up itself.
* The clean-up is one critical section: it ends the timer's right to post and takes back an
  exception that was posted but not yet delivered. After it, nothing of this call is pending,
  and what runs next (the handler, the caller's code) is never interrupted by this call.
* The clean-up is repeated by an outer ``finally``, so another exception that cuts the first
  one short (a ``KeyboardInterrupt``, the cut-off of an enclosing call) cannot leave the timer
  armed.
* Calls in different threads do not meet: each call has its own timer, its own lock and its own
  exception class, and the exception is posted to the thread that made the call.

Two things the helper cannot do. A thread has room for ONE pending asynchronous exception, so
of two nested limits that expire within the same few microseconds only one is delivered, and
the enclosing call may miss its own limit and run on to its end; it is never interrupted at a
place where nothing is waiting for it. And Python prints and drops an exception that is raised
inside a ``__del__`` or a weak-reference callback, so a function that happens to run one at the
very instant the exception lands is not cut off (the call then ends late, with its own answer).
"""

import functools
import inspect
import threading
import time
from contextvars import ContextVar, copy_context
from typing import Any, Callable, List, Optional, Tuple, Type, TypeVar

try:
    import ctypes
    _SET_ASYNC_EXC: Optional[Any] = ctypes.pythonapi.PyThreadState_SetAsyncExc
except Exception:                       # an interpreter without ctypes, or without the C API through it
    ctypes = None                       # type: ignore[assignment]
    _SET_ASYNC_EXC = None

__all__ = ["DeadlineReached", "SearchTimeout", "instant", "passed", "remaining_ms", "run_until",
           "time_limited", "current_deadline", "check_deadline", "TIME_LIMITED"]

T = TypeVar("T")


class DeadlineReached(Exception):
    """A search ran past its deadline (raised by the search, caught at its entry point)."""


class SearchTimeout(TimeoutError):
    """A search reached its ``timeout`` before it had an answer (see :func:`time_limited`).

    Raised by a search whose answer has no "not decided" value: a ``bool``, a model or
    ``None``, a list of models. Returning ``False`` or ``None`` at the limit would be an
    answer the search never reached, so the call ends with this exception instead. A
    ``TimeoutError``, so a caller that already handles one handles this too.
    """


def instant(timeout_ms: Optional[float]) -> Optional[float]:
    """The ``perf_counter`` instant ``timeout_ms`` milliseconds from now; ``None`` for no limit.

    A limit longer than the platform can wait (``threading.TIMEOUT_MAX``: about 49 days on
    Windows, centuries elsewhere; ``math.inf`` on every platform) is no limit, and is ``None``
    too: a timer, a subprocess wait and a solver all fail on a wait they cannot represent.
    """
    if timeout_ms is None or timeout_ms > threading.TIMEOUT_MAX * 1000.0:
        return None
    return time.perf_counter() + timeout_ms / 1000.0


def passed(deadline: Optional[float]) -> bool:
    """True iff ``deadline`` (an instant from :func:`instant`) is in the past; never for ``None``."""
    return deadline is not None and time.perf_counter() > deadline


def remaining_ms(deadline: Optional[float]) -> Optional[float]:
    """The milliseconds left until ``deadline`` (not below 0), or ``None`` for no limit."""
    if deadline is None:
        return None
    return max(0.0, (deadline - time.perf_counter()) * 1000.0)


class _Interrupted(BaseException):
    """Delivered into the calling thread at the deadline by :func:`run_until`.

    A ``BaseException``, so that a broad ``except Exception`` somewhere in the interrupted code
    cannot swallow it; :func:`run_until` is the only place that catches it.
    """


#: Whether this interpreter can raise an exception in a running thread (CPython can).
_CAN_INTERRUPT = _SET_ASYNC_EXC is not None


def _set_async_exception(thread_id: int, exception: Optional[type]) -> int:
    """Ask the interpreter to raise ``exception`` in thread ``thread_id`` (``None`` clears a pending one)."""
    assert _SET_ASYNC_EXC is not None
    return _SET_ASYNC_EXC(ctypes.c_ulong(thread_id), ctypes.py_object(exception) if exception else None)


#: The states of a :class:`_Cutoff`.
_IDLE = 0       # the function has not begun: a timer that runs out now only notes it
_ARMED = 1      # the function runs under the limit: a timer that runs out now posts
_POSTED = 2     # the interruption was posted: delivered by now, or still pending
_EXPIRED = 3    # the timer ran out before the function began: the function must not run
_DONE = 4       # the call is over: the timer has no right left


class _Cutoff:
    """What the calling thread and the timer thread of one :func:`run_until` call share.

    A state that only changes under one lock, so that the two never disagree about whether an
    interruption has been posted:

    * ``_IDLE`` → ``_ARMED`` when the calling thread is about to run the function (:meth:`arm`);
    * ``_ARMED`` → ``_POSTED`` when the timer runs out and posts the interruption to the thread
      (:meth:`fire`);
    * ``_IDLE`` → ``_EXPIRED`` when the timer runs out first, which tells :meth:`arm` that the
      limit is over already (nothing is posted: the thread is not inside the guarded region);
    * any state → ``_DONE`` on :meth:`disarm`, which withdraws a posted interruption that was not
      delivered yet.

    Every call has its own exception class, so a nested call is cut off by its own timer and by
    no other.

    The timer itself is NOT a field. A timer that this object also pointed back to would make a
    reference cycle, and a cycle's garbage is collected whenever the collector next runs: its
    clean-up (a weak-reference callback of the ``threading`` module that drops the finished timer
    thread) would then run in the middle of some later call's function, and an exception
    delivered into such a callback is printed and dropped, which loses that call's cut-off.
    Without the cycle the timer thread's object dies, by its reference count, when
    :func:`run_until` returns.
    """

    __slots__ = ("thread_id", "interrupt", "_lock", "_state")

    def __init__(self) -> None:
        self.thread_id = threading.get_ident()
        self.interrupt: Type[BaseException] = type("_Interrupted", (_Interrupted,), {})
        self._lock = threading.Lock()
        self._state = _IDLE

    def fire(self) -> None:
        """Run on the timer thread when the limit is over."""
        with self._lock:
            if self._state == _ARMED:
                self._state = _POSTED
                _set_async_exception(self.thread_id, self.interrupt)
            elif self._state == _IDLE:
                self._state = _EXPIRED

    def arm(self) -> bool:
        """Let the timer post from now on; False if its limit is over already (run nothing)."""
        with self._lock:
            if self._state != _IDLE:
                return False
            self._state = _ARMED
            return True

    def disarm(self) -> None:
        """End the timer's right to post, and take back an interruption it posted and left pending.

        Idempotent, so that a second call can complete a first one that another exception cut
        short: a state that is not ``_DONE`` yet says what is left to do.
        """
        with self._lock:                                # a timer that is posting has finished by now
            if self._state == _POSTED:
                _set_async_exception(self.thread_id, None)
            self._state = _DONE


def run_until(deadline: Optional[float], function: Callable[[], T]) -> Tuple[bool, Optional[T]]:
    """Run ``function()``; return ``(True, value)``, or ``(False, None)`` if it was cut off at ``deadline``.

    ``deadline`` is an instant from :func:`instant`; ``None`` means no limit, and then this is a
    plain call (as it is for an instant further away than a timer can wait, which no caller
    lives to see). A deadline that has passed already runs nothing, and so does one that passes
    while the call is being set up (the answer is ``(False, None)`` either way). When the
    deadline passes while ``function`` is still running, an exception is raised in this thread
    at the next bytecode and ends it: the result is ``(False, None)`` and nothing the function
    built is returned. An interruption that arrives after the function returned, or inside the
    clean-up of this call, is absorbed: the result is then ``(False, None)`` if it cut the
    return short and ``(True, value)`` if the function had finished. Nothing of this call is
    ever raised into the caller, whatever the limit and however many threads call at once. A
    function that finishes first costs one timer thread and nothing else. Nested calls are
    independent: each cuts off only its own function (see the module docstring for the one
    case in which an enclosing call can be late). On an interpreter that cannot raise an
    exception in a running thread the function simply runs to its end.

    ``function`` must be safe to abandon half-way (see the module docstring), and must not catch
    ``BaseException``. An exception that ``function`` raises on its own propagates unchanged.
    Under a limit it runs in a copy of the context (:func:`contextvars.copy_context`): it sees
    the context variables of the caller, and what it sets ends with it.
    """
    if deadline is None or not _CAN_INTERRUPT:
        return True, function()
    if passed(deadline):
        return False, None
    wait = max(0.0, deadline - time.perf_counter())
    if wait > threading.TIMEOUT_MAX:
        return True, function()
    cutoff = _Cutoff()
    timer = threading.Timer(wait, cutoff.fire)
    timer.daemon = True
    value: Optional[T] = None
    finished = False
    try:
        try:
            try:
                timer.start()                           # cannot post yet: the call is not armed
                if cutoff.arm():
                    value = copy_context().run(function)
                    finished = True
            finally:
                cutoff.disarm()
                timer.cancel()
        except cutoff.interrupt:
            pass
    finally:
        cutoff.disarm()                                 # again: finishes a clean-up that was cut short
        timer.cancel()
    return finished, (value if finished else None)


#: Every search :func:`time_limited` has wrapped, in the order they were wrapped.
TIME_LIMITED: List[Callable[..., Any]] = []

_TIME_LIMIT_NOTE = (
    "**Time limit.** ``timeout`` (milliseconds, keyword only; ``None``, the default, sets no "
    "limit) ends the search when it is reached, by raising "
    ":class:`~unicode_logic_kit.SearchTimeout`: no value this function returns means "
    "\"not decided\", so none is returned for a search that did not finish.")


def _check_timeout(caller: str, timeout: Any) -> float:
    """``timeout``, a number of milliseconds, or ``ValueError`` naming ``caller``."""
    if (isinstance(timeout, bool) or not isinstance(timeout, (int, float))
            or timeout != timeout or timeout <= 0):         # nan is the number unequal to itself
        raise ValueError(f"{caller}: timeout must be a positive number of milliseconds "
                         f"(or None for no limit), got {timeout!r}")
    return timeout


def _with_note(doc: Optional[str]) -> str:
    """``doc`` with :data:`_TIME_LIMIT_NOTE` appended at the indentation of its body."""
    if not doc:
        return _TIME_LIMIT_NOTE
    body = doc.expandtabs().splitlines()[1:]
    indents = [len(line) - len(line.lstrip()) for line in body if line.strip()]
    indent = " " * (min(indents) if indents else 0)
    return doc.rstrip() + "\n\n" + indent + _TIME_LIMIT_NOTE + "\n"


#: The deadline of the innermost :func:`time_limited` call running in this context, or None.
_CURRENT_DEADLINE: "ContextVar[Optional[float]]" = ContextVar("ufk_search_deadline", default=None)


def current_deadline() -> Optional[float]:
    """The instant the time-limited search running now must end by, or ``None`` for no limit.

    Set by :func:`time_limited` for the length of a call, and inherited by every call made
    inside it, so a step that waits outside Python (a solver's own search, a subprocess)
    can bound that wait itself: :func:`run_until` cannot end a call into C before it returns.
    """
    return _CURRENT_DEADLINE.get()


def check_deadline(caller: str) -> None:
    """Raise :class:`SearchTimeout` when the deadline of the running search has passed."""
    deadline = _CURRENT_DEADLINE.get()
    if passed(deadline):
        raise SearchTimeout(f"{caller}: no answer within the time limit")


def time_limited(function: Optional[Callable[..., T]] = None, *,
                 cooperative: bool = False) -> Any:
    """Give the search ``function`` a keyword-only ``timeout`` in milliseconds.

    ``timeout=None`` (the default) calls ``function`` as it is, under the limit of an
    enclosing time-limited call if there is one. A number runs it with that limit (or the
    enclosing one, if that ends earlier): a call that finishes in time returns what it
    returns, and one that does not raises :class:`SearchTimeout`. An exception ``function``
    raises on its own propagates unchanged. The limit counts from the call, so the whole
    search, its preparation included, shares one budget.

    By default the limit is enforced by :func:`run_until`, which ends Python code at the next
    bytecode; a call into C code (a long ``itertools`` step) ends when it returns.
    ``cooperative=True`` is for a function whose time goes into waits outside Python (a
    solver's search, a subprocess): it is not interrupted, and enforces the limit itself,
    reading :func:`current_deadline` at every such wait and raising :class:`SearchTimeout`.
    The limit is visible to :func:`current_deadline` in both modes, to every call inside.

    ``function`` must be safe to abandon half-way (see the module docstring) and must not
    take a ``timeout`` of its own. The wrapped function's signature and docstring show the
    new keyword, and it is listed in :data:`TIME_LIMITED`.
    """
    if function is None:
        return lambda f: time_limited(f, cooperative=cooperative)
    signature = inspect.signature(function)
    if "timeout" in signature.parameters:
        raise TypeError(f"time_limited: {function.__qualname__} already takes a timeout")
    parameters = list(signature.parameters.values())
    at = next((i for i, p in enumerate(parameters) if p.kind is inspect.Parameter.VAR_KEYWORD),
              len(parameters))
    parameters.insert(at, inspect.Parameter("timeout", inspect.Parameter.KEYWORD_ONLY,
                                            default=None, annotation=Optional[int]))

    @functools.wraps(function)
    def limited(*args: Any, timeout: Optional[float] = None, **kwargs: Any) -> T:
        if timeout is None:
            return function(*args, **kwargs)
        mine = instant(_check_timeout(function.__qualname__, timeout))
        outer = _CURRENT_DEADLINE.get()
        deadline = min((d for d in (outer, mine) if d is not None), default=None)
        token = _CURRENT_DEADLINE.set(deadline)
        try:
            if cooperative:
                return function(*args, **kwargs)
            finished, value = run_until(deadline, lambda: function(*args, **kwargs))
        finally:
            _CURRENT_DEADLINE.reset(token)
        if not finished:
            raise SearchTimeout(f"{function.__qualname__}: no answer within the "
                                f"{timeout} ms limit")
        return value  # type: ignore[return-value]

    limited.__signature__ = signature.replace(parameters=parameters)  # type: ignore[attr-defined]
    limited.__doc__ = _with_note(function.__doc__)
    TIME_LIMITED.append(limited)
    return limited
