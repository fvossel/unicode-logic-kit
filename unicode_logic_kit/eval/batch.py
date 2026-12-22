"""Batch/cache infrastructure for mass evaluation (10k+ formulas).

:func:`batch_decide` runs :func:`unicode_logic_kit.api.prove` over many tasks at
once, adding three things a single ``prove()`` call does not need but a
10k-formula evaluation run cannot do without:

* **Never abort the batch.** A task is a raw ``{"id", "formula", "premises"}``
  dict; ``formula``/each ``premises`` entry may be a parsed
  :class:`~unicode_logic_kit.fol.nodes.Node` or raw text. Text goes through
  :func:`unicode_logic_kit.api.parse_any`. A parse failure becomes an
  ``"error"``/``"parse"`` result for THAT task — it is recorded, never raised,
  and never stops the remaining tasks from running. So does whatever else the
  CONTENT of one task causes: a formula the routes have no reading of is that
  task's ``"unknown"``/``"unsupported"``, and a failure while deciding it its
  ``"error"``/``"infra"``. (A mistake of the CALL, which every task would meet — an
  unknown backend name, a backend that is not installed, an option no backend
  reads, a backend that does not decide the ``logic=`` that was named — is a
  different thing: a caller bug, not per-formula noise, and it still raises,
  exactly as :func:`~unicode_logic_kit.api.prove` does.)
* **Content-addressed caching.** With ``cache_dir`` set, every task's decision
  is looked up under a key derived from everything that could change the
  answer: the formula, the premises, the backend selection, the logic, the
  timeout, the extra options, the version of this kit (whose own provers have
  no version of their own), and each effective backend's own reported
  ``solver_version()`` (K1 — see :func:`_cache_key`'s docstring) — all of
  it, not just the formula, because the same formula decided with a
  different backend chain, a tighter timeout, or a different external tool
  version is not the same cache entry. A task that cannot be written into a
  key (an option value without a stable text, a formula nested too deep to
  serialise) is decided without the cache, never refused. A hit returns the stored
  :class:`~unicode_logic_kit.atp.protocol.Verdict` dict WITHOUT calling any
  backend. Only definitive/UNKNOWN verdicts are cached — an ``"error"``
  verdict (infra failure, e.g. a subprocess crash) is never cached, so a
  transient failure does not poison the cache for a formula that would
  otherwise decide cleanly on retry.
* **Process-based parallelism.** ``jobs > 1`` fans the (post-cache, post-parse)
  work out over a ``ProcessPoolExecutor``, never threads: Z3's ``Solver`` and
  the kit's other backends share process-global state (Z3 contexts in
  particular are documented as not thread-safe), so THREADS would risk
  cross-task interference invisible in a small test but real at 10k-formula
  scale. Processes are the correct isolation unit. Per the project's
  parallelism cap, ``jobs`` is clamped to ``min(jobs, 8)`` regardless of what
  is requested. ``jobs=1`` (the default) never touches
  ``ProcessPoolExecutor`` — no spawn overhead for the common single-worker
  case.

Result shape: ``batch_decide`` returns a ``list[dict]``, one entry per input
task, in INPUT ORDER (parallel execution does not reorder results) —
``{"id": ..., "verdict": Verdict.to_dict(), "cached": bool}``. With
``results_path`` set, the same list is also appended to that path as JSONL
(one JSON object per line, in the same order).
"""

import hashlib
import inspect
import json
import os
import pickle
import tempfile
from dataclasses import fields, is_dataclass
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

from ..atp.protocol import (
    _DEFAULT_CHAINS, ERROR, UNKNOWN, BackendUnavailable, Verdict, default_chain, get_backend,
    plan_options,
)
from ..fol.nodes import Node
from ..fol.serialize import deserialize as _fol_deserialize
from ..fol.serialize import serialize as _fol_serialize
from ._jsonl import append_rows

__all__ = ["batch_decide"]

# Project-wide parallelism cap (see memory: "cap all parallelism at 8").
_MAX_JOBS = 8


# ---------------------------------------------------------------------------
# Task resolution: Node | str -> Node, never raising
# ---------------------------------------------------------------------------

def _resolve_one(value) -> "tuple[Optional[Node], Optional[str]]":
    """Resolve one formula/premise value to a ``Node``, or an error message.

    Returns ``(node, None)`` on success, ``(None, message)`` on failure.
    Never raises: a parser exception is caught and turned into ``message``.
    """
    if isinstance(value, Node):
        return value, None
    if isinstance(value, str):
        from .. import api          # lazy: avoid import-time cost/cycles

        parsed = api.parse_any(value)
        if not parsed.ok:
            message = parsed.errors[-1]["message"] if parsed.errors else "unparseable"
            return None, message
        return parsed.formula, None
    return None, f"unsupported formula/premise type: {type(value).__name__}"


def _resolve_task(task: dict) -> Tuple[Any, Optional[Node], List[Node], Optional[str]]:
    """Resolve a task dict to ``(id, formula, premises, error)``.

    ``error`` is ``None`` on success; on failure ``formula`` is ``None``, ``premises``
    is empty and ``error`` is a human-readable message (formula error, or
    ``"premise <i>: ..."`` for a bad premise).
    """
    task_id = task["id"]
    formula, err = _resolve_one(task["formula"])
    if err is not None:
        return task_id, None, [], err
    premises: List[Node] = []
    for i, raw in enumerate(task.get("premises") or []):
        node, perr = _resolve_one(raw)
        if node is None:
            return task_id, None, [], f"premise {i}: {perr}"
        premises.append(node)
    return task_id, formula, premises, None


def _error_result(task_id: str, message: str) -> dict:
    """Build the per-task result dict for a parse failure (status=error)."""
    verdict = Verdict(ERROR, "batch", reason="parse", detail=message)
    return {"id": task_id, "verdict": verdict.to_dict(), "cached": False}


# ---------------------------------------------------------------------------
# Content-addressed cache
# ---------------------------------------------------------------------------

class _NoStableText(Exception):
    """A value has no text that is the same in every process, so no key can hold it."""


def _stable(value: Any) -> Any:
    """``value`` as JSON data that is equal for equal values, in every process.

    What an option may be: a JSON scalar, a node, a mapping, a list, tuple or set of such
    values, an object with a ``to_dict`` (a ``Signature``) or a dataclass. The kind is written
    beside the data where two kinds would otherwise read alike.

    Raises:
        _NoStableText: any other value (a function, an open file).
    """
    if value is None or isinstance(value, (bool, int, float, str)):
        return value
    if isinstance(value, Node):
        return {"node": _fol_serialize(value)}
    if isinstance(value, (list, tuple)):
        return [_stable(item) for item in value]
    if isinstance(value, (set, frozenset)):
        return {"set": sorted((_stable(item) for item in value), key=_json)}
    if isinstance(value, Mapping):
        return {"mapping": sorted(([_stable(k), _stable(v)] for k, v in value.items()),
                                  key=_json)}
    name = f"{type(value).__module__}.{type(value).__qualname__}"
    if callable(getattr(value, "to_dict", None)) and not isinstance(value, type):
        return {name: _stable(value.to_dict())}
    if is_dataclass(value) and not isinstance(value, type):
        return {name: {f.name: _stable(getattr(value, f.name)) for f in fields(value)}}
    raise _NoStableText(f"{type(value).__name__} has no stable text")


def _json(data: Any) -> str:
    return json.dumps(data, sort_keys=True, separators=(",", ":"))


def _cache_key(formula: Node, premises: Sequence[Node],
              backends: Optional[Sequence[str]], logic: str, timeout: int,
              options: dict) -> Optional[str]:
    """sha256 of the canonical JSON of everything that can change the answer.

    ``None`` when the task cannot be written down (an option value without a stable text, a
    formula nested deeper than the serialiser can follow): it is decided without the cache.

    Four properties matter for correctness (all pinned by tests):

    - The backend list enters the key IN THE CALLER'S ORDER — ``prove``'s
      chain is order-sensitive (the first definitive backend wins), so
      ``["z3", "resolution"]`` and ``["resolution", "z3"]`` are different
      queries and must never share a cache entry.
    - ``logic="auto"`` is resolved by the function ``prove`` itself resolves it
      with (``api._detect_logic``), and ``backends=None`` (the caller wants
      the default chain) to the CONCRETE chain that would run —
      ``default_chain`` over that logic — because the default chain is
      install-dependent (the optional cvc5 extra joins it when importable): a
      cache populated before an install change must not keep answering for the
      old chain.
    - The version of the kit is part of the key: its own provers report no
      ``solver_version()``, and what they answer (and which chain a logic has)
      changes with the kit alone.
    - Each concrete backend NAME in the effective chain (the caller's own
      list, or the resolved default chain above) also contributes its
      OWN ``solver_version()`` (K1: an upgraded/downgraded external tool —
      a new Vampire build, a different HETS image, a bumped ``cvc5`` pip
      package — must invalidate a cache entry the old tool's answer is
      stored under, exactly like the install-dependent default-chain
      resolution above). This is queried HERE, in the parent process,
      once per (cache-missing) task in Pass 1 — BEFORE any
      ``ProcessPoolExecutor`` dispatch — so it is each backend's own
      PROCESS-LOCAL memoization (``atp.protocol._binary_version`` for the
      subprocess-spawning backends, the analogous one-shot caches in
      ``hets_backend``/``cvc5_backend``) that keeps this cheap across a
      10k-task batch: the FIRST task naming a given backend pays one
      subprocess/HTTP/importlib round trip, every later task naming that
      same backend in the same process is free. Do not "simplify" this
      away by hoisting the lookup out of the per-task call — the
      per-backend memoization already IS the hoisting, at finer grain
      (per binary/server/package, not per whole cache-key computation),
      and doing it per task here is what lets a mid-batch install change
      (rare, but the whole point of the 0.108.0-vs-upgraded-HETS-image
      scenario this item exists for) still show up correctly for every
      task decided after it.

    ``json.dumps(..., sort_keys=True)`` canonicalises dict-key order
    recursively, so ``options``/``solver_versions`` need no manual sorting.
    """
    from .. import __version__, api          # lazy: avoid import-time cost/cycles

    effective_logic = api._detect_logic(formula, premises) if logic == "auto" else logic
    if backends is not None:
        effective_backends = list(backends)
        backend_material = effective_backends
    else:
        effective_backends = list(default_chain(effective_logic))
        backend_material = ["default", *effective_backends]

    solver_versions = {name: get_backend(name).solver_version()
                       for name in effective_backends}

    try:
        blob = _json({
            "kit": __version__,
            "formula": _fol_serialize(formula),
            "premises": [_fol_serialize(p) for p in premises],
            "backends": backend_material,
            "solver_versions": solver_versions,
            "logic": logic,
            "effective_logic": effective_logic,
            "timeout": timeout,
            "options": _stable(options),
        })
    except (_NoStableText, RecursionError):
        return None
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()


def _cache_path(cache_dir: str, key: str) -> str:
    return os.path.join(cache_dir, f"{key}.json")


def _cache_read(cache_dir: str, key: str) -> Optional[dict]:
    """Return the cached verdict dict, or ``None`` on a miss.

    A corrupt/unreadable cache entry is treated as a miss (never raises) —
    a damaged file must not take down a 10k-task batch.
    """
    path = _cache_path(cache_dir, key)
    try:
        with open(path, "r", encoding="utf-8") as fh:
            return json.load(fh)
    except FileNotFoundError:
        return None
    except (OSError, json.JSONDecodeError):
        return None


def _cache_write(cache_dir: str, key: str, verdict_dict: dict) -> None:
    """Write ``verdict_dict`` under ``key``, atomically (tmp file + replace)."""
    os.makedirs(cache_dir, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(prefix=".batch-cache-", suffix=".json",
                                    dir=cache_dir)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(verdict_dict, fh)
        os.replace(tmp_path, _cache_path(cache_dir, key))
    except BaseException:
        try:
            os.remove(tmp_path)
        except OSError:
            pass
        raise


# ---------------------------------------------------------------------------
# Deciding: sequential (jobs=1) and per-process worker (jobs>1)
# ---------------------------------------------------------------------------

def _decide(formula: Node, premises: Sequence[Node],
           backends: Optional[Sequence[str]], logic: str, timeout: int,
           options: dict) -> Verdict:
    """Call :func:`unicode_logic_kit.api.prove` for one resolved task.

    An exception that the content of the task causes becomes the task's own verdict; one that
    the call itself causes (:func:`_check_call`) is raised, because no task could avoid it.
    """
    from .. import api          # lazy: avoid import-time cost/cycles

    try:
        return api.prove(formula, list(premises), logic=logic, backends=backends,
                         timeout=timeout, **options)
    except BackendUnavailable:
        raise
    except Exception as exc:
        _check_call(backends, logic, options)
        detail = f"{type(exc).__name__}: {exc}"
        if isinstance(exc, (ValueError, NotImplementedError)):     # a refusal of the formula
            return Verdict(UNKNOWN, "batch", reason="unsupported", detail=detail)
        return Verdict(ERROR, "batch", reason="infra", detail=detail)


def _check_call(backends: Optional[Sequence[str]], logic: str, options: dict) -> None:
    """Raise what is wrong with a call of :func:`batch_decide` whatever its tasks are.

    That is a call :func:`~unicode_logic_kit.api.prove` refuses before it reads a formula: an
    unknown backend or logic, a backend that does not decide the logic, an option that no
    backend of the chain reads, a signature of the wrong kind. With ``logic="auto"`` the content
    of a task chooses the logic, so the call is wrong only if it is wrong for every logic there
    is.
    """
    from .. import api          # lazy: avoid import-time cost/cycles

    own = inspect.signature(api.prove).parameters
    forwarded = {name: value for name, value in options.items() if name not in own}
    failure: Optional[Exception] = None
    # "fol" first: its message is the one to show when every logic fails
    for candidate in ([logic] if logic != "auto"
                      else ["fol", *sorted(_DEFAULT_CHAINS.keys() - {"fol"})]):
        try:
            chain = tuple(backends) if backends is not None else default_chain(candidate)
            for name in chain:
                if candidate not in get_backend(name).logics:
                    raise ValueError(f"batch_decide: backend {name!r} does not support logic "
                                     f"{candidate!r}.")
            plan_options("batch_decide", chain, candidate, forwarded)
            if options.get("signature") is not None:
                api._signature_premises("batch_decide", options["signature"], "fol")
            return
        except (ValueError, TypeError) as exc:
            failure = failure or exc
    if failure is not None:
        raise failure


def _payload(task_id: Any, formula: Node, premises: Sequence[Node],
             backends: Optional[Sequence[str]], logic: str, timeout: int,
             options: dict) -> Optional[dict]:
    """The task as :func:`_worker_decide` reads it, or ``None`` when it cannot be sent.

    A formula nested deeper than the serialiser (or pickle, which goes as deep) can follow is
    decided in this process.
    """
    payload = {
        "id": task_id,
        "backends": list(backends) if backends is not None else None,
        "logic": logic,
        "timeout": timeout,
        "options": options,
    }
    try:
        payload["formula"] = _fol_serialize(formula)
        payload["premises"] = [_fol_serialize(p) for p in premises]
        pickle.dumps(payload)
    except RecursionError:
        return None
    return payload


def _worker_decide(payload: dict) -> dict:
    """``ProcessPoolExecutor`` target — MUST stay module-level for Windows
    spawn (it pickles the target by qualified name, not by closure).

    ``payload`` carries only JSON-safe, picklable data: formulas/premises
    serialised via :mod:`unicode_logic_kit.fol.serialize` rather than raw
    ``Node`` objects, so the payload does not depend on ``Node``'s own
    pickle-ability (which the batch layer should not have to assume).
    Deserialises, decides, and returns ``{"id", "verdict"}`` (a plain dict,
    itself picklable back to the parent process).
    """
    formula = _fol_deserialize(payload["formula"])
    premises = [_fol_deserialize(p) for p in payload["premises"]]
    verdict = _decide(formula, premises, payload["backends"], payload["logic"],
                      payload["timeout"], payload["options"])
    return {"id": payload["id"], "verdict": verdict.to_dict()}


# ---------------------------------------------------------------------------
# batch_decide
# ---------------------------------------------------------------------------

def batch_decide(tasks: Iterable[dict], *,
                 backends: Optional[Sequence[str]] = None,
                 logic: str = "auto", timeout: int = 10000, jobs: int = 1,
                 cache_dir: Optional[str] = None,
                 results_path: Optional[str] = None,
                 options: Optional[dict] = None) -> List[dict]:
    """Decide a batch of entailment tasks, with caching and process fan-out.

    Args:
        tasks: an iterable of ``{"id": str, "formula": Node | str,
            "premises": optional list[Node | str]}`` dicts. Text values go
            through :func:`unicode_logic_kit.api.parse_any`; a parse failure is
            recorded as an ``"error"``/``"parse"`` result for that task alone
            — it never aborts the batch.
        backends: forwarded to :func:`unicode_logic_kit.api.prove` for every
            task (``None`` = the logic's default chain).
        logic: forwarded to ``prove`` for every task (``"auto"`` routes each
            formula by its own syntax, independently per task).
        timeout: forwarded to ``prove`` for every task, in milliseconds.
        jobs: worker processes for the decide step. Clamped to
            ``min(jobs, 8)``. ``jobs<=1`` runs sequentially in this process
            (no ``ProcessPoolExecutor``, no spawn overhead), and so does a
            formula nested too deep to be sent to another process; ``jobs>1`` uses
            one because Z3 (and the kit's other backends) are not
            thread-safe — see the module docstring. CAVEAT for CUSTOM
            backends: worker processes are SPAWNED (fresh interpreters), so
            a backend registered at RUNTIME via ``register_backend`` (e.g.
            inside a script's ``__main__`` block or a test body) does not
            exist in the workers and its tasks come back as unknown-backend
            errors; with ``jobs>1``, register custom backends at the top
            level of an importable module (imported by the workers when they
            re-import this package), or run with ``jobs=1`` — the same
            constraint ``atp.portfolio.portfolio_prove`` documents for its
            own process pool.
        cache_dir: when set, a content-addressed on-disk cache (see
            :func:`_cache_key`). A hit returns the stored verdict WITHOUT
            calling any backend; a miss decides normally and writes the
            result (unless its status is ``"error"``).
        results_path: when set, the full ordered result list is also
            appended to this path as JSONL (one JSON object per line).
        options: extra keyword options forwarded to every backend in every
            task's chain (mirrors ``prove``'s ``**options``, and ``signature=``
            among them); also folded into the cache key. A value that has no
            stable text (a callable) is accepted all the same, and the batch
            then decides without the cache.

    Returns:
        A ``list[dict]``, one entry per task, in INPUT ORDER:
        ``{"id": task_id, "verdict": Verdict.to_dict(), "cached": bool}``.

    Note:
        A mistake of the call that no task could avoid (an unknown backend name,
        a backend that is not installed, an option no backend reads, a named
        backend that does not support the ``logic=`` that was named) is a
        caller bug, not per-formula noise, and still raises — exactly as a
        direct ``prove()`` call would. What the content of one task causes
        becomes that task's result: a text that does not parse
        (``"error"``/``"parse"``), a formula its chain refuses, and, with
        ``logic="auto"``, a formula of a logic the named backends do not decide
        (both ``"unknown"``/``"unsupported"``, with the refusal in ``detail``).
    """
    options = dict(options) if options else {}
    jobs = max(1, min(int(jobs), _MAX_JOBS))

    resolved = [_resolve_task(task) for task in tasks]
    results: Dict[int, dict] = {}       # by position in `tasks`

    # Pass 1: parse errors -> immediate results; cache lookups -> immediate
    # hits; everything else queued for the decide step (sequential or pool).
    pending_indices: List[int] = []
    pending: List[tuple] = []          # (task_id, formula, premises, cache_key)
    for i, (task_id, formula, premises, err) in enumerate(resolved):
        if err is not None:
            results[i] = _error_result(task_id, err)
            continue
        assert formula is not None          # a task without an error has its formula
        key = (_cache_key(formula, premises, backends, logic, timeout, options)
               if cache_dir else None)
        if cache_dir and key is not None:
            cached_dict = _cache_read(cache_dir, key)
            if cached_dict is not None:
                results[i] = {"id": task_id, "verdict": cached_dict, "cached": True}
                continue
        pending_indices.append(i)
        pending.append((task_id, formula, premises, key))

    # Pass 2: decide the cache misses.
    if pending:
        verdict_dicts: List[Optional[dict]] = [None] * len(pending)
        if jobs > 1:
            from concurrent.futures import ProcessPoolExecutor

            sent: List[int] = []           # positions in `pending` that a worker decides
            payloads = []
            for position, (task_id, formula, premises, _key) in enumerate(pending):
                payload = _payload(task_id, formula, premises, backends, logic, timeout, options)
                if payload is not None:
                    sent.append(position)
                    payloads.append(payload)
            with ProcessPoolExecutor(max_workers=jobs) as executor:
                # .map preserves input order in its output, so the zip stays
                # aligned with `sent`.
                for position, result in zip(sent, executor.map(_worker_decide, payloads)):
                    verdict_dicts[position] = result["verdict"]
        for position, (_task_id, formula, premises, _key) in enumerate(pending):
            if verdict_dicts[position] is None:
                verdict_dicts[position] = _decide(
                    formula, premises, backends, logic, timeout, options).to_dict()

        for idx, (task_id, _formula, _premises, key), verdict_dict in zip(
                pending_indices, pending, verdict_dicts):
            assert verdict_dict is not None         # sent to a worker or decided here
            if cache_dir and key is not None and verdict_dict.get("status") != ERROR:
                _cache_write(cache_dir, key, verdict_dict)
            results[idx] = {"id": task_id, "verdict": verdict_dict, "cached": False}

    in_order = [results[i] for i in range(len(resolved))]      # every index was filled once

    if results_path:
        append_rows(results_path, in_order)

    return in_order
