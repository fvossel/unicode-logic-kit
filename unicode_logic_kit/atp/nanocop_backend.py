"""nanoCoP-M as an opt-in modal backend with a MANDATORY cross-check.

nanoCoP-M (Jens Otten, http://leancop.de/nanocop-m/, GPL) is one of the
very few provers that decide FIRST-ORDER modal logic natively — with
explicit domain conditions (constant / cumulative / varying), which the
kit's own QML embedding can only approximate. That power comes with two
sharp edges this module manages instead of hiding:

1. **It is a Prolog program the user configures.** The shipped
   ``nanocopm.sh`` hard-codes LOGIC (d/t/s4/s5) and DOMAIN
   (const/cumul/vary) as shell variables and needs an ECLiPSe or
   SWI-Prolog install. This backend therefore never guesses an
   installation: discovery is ``$UFK_NANOCOP_CMD`` (the user's configured
   wrapper script; prefix ``wsl:`` for the WSL route) → ``nanocopm.sh`` on
   PATH → the same name inside WSL. The script prints which configuration
   actually ran (``… is a modal (s4/cumul) Theorem``) and this backend
   PARSES that back: if the caller requested ``frame=``/``domain=``
   options and the script's report disagrees, the verdict is an ERROR
   telling the user to reconfigure their script — never a silently wrong
   logic. ``frame=`` is the option every modal backend of the kit reads
   (``"D"``, ``"T"``, ``"S4"``, ``"S5"``; the script knows no other). A
   chain or portfolio with further members runs nanoCoP-M only when the call
   names the frame: without it this backend answers for the frame of its
   script and the others for K, two questions whose answers must not be
   compared.
2. **The roadmap's mandatory cross-check.** Connection provers earn their
   keep exactly where other methods time out, so their claims must be
   independently checked (the kit granted nanoCoP-M opt-in status ONLY
   under this condition). Policy, asymmetric on purpose:

   * ``Theorem`` → the kit re-runs ``modal-tableau`` on the same problem
     (``qml``, with the script's frame and domain condition, on a quantified one).
     Agreement or an inconclusive tableau keeps PROVED (with the
     cross-check outcome in ``detail``); a tableau REFUTATION raises the
     soundness alarm as an ERROR verdict — two definitive answers may
     never disagree silently.
   * ``Non-Theorem`` → only a ``kripke-enum`` COUNTERMODEL turns it into
     REFUTED (then the countermodel is the certificate, carried in the
     verdict); without one the claim stays UNKNOWN/``incomplete`` with
     the Non-Theorem noted in ``detail``. First-order modal validity is
     undecidable, so a proof-search failure — even from the script's
     COMP=y "complete" strategy — is not a refutation certificate this
     kit will vouch for on its own.

Input syntax (from the shipped ReadMe, v2.0, verified): the problem file
contains ``f(<formula>).`` with ``~`` negation, ``#`` box, ``*`` diamond,
``,`` conjunction, ``;`` disjunction, ``=>``, ``<=>``, ``all X:`` /
``ex X:`` quantifiers; atoms are Prolog terms. A predicate name has its
first letter folded down (``P``→``p``), a constant or function name is
written as it is, and either is quoted when it is no bare Prolog atom
(``'New York'``, ``'a-b'``, ``'_a'``): unquoted, Prolog would read a variable,
another term, or nothing. The mapping must be injective — ``P``/``p``
colliding on ``p`` refuses loudly (the same discipline as the NXF exporter's
collision check) — and a predicate spelled like an operator of the input
language (``all``, ``*``) is refused: quoting does not change which term
Prolog reads. A bound variable is written ``x``→``X`` where that is a Prolog
variable of its own, and under a generated name otherwise.
Fragment: Box/Diamond + classical connectives + ∀/∃ over
predicates/constants/variables. Everything else (Knows/temporal/deontic
operators, functions with clashing names, sorted nodes, …) is refused as
unsupported, never approximated.

Output contract (from ``nanocopm.sh``): exit 0 + ``… is a modal
(<logic>/<domain>) Theorem`` on proof; exit 1 + ``… Non-Theorem`` on
disproof (printed only by COMP=y strategy slots); exit 2 / ``Timeout`` on
budget exhaustion.
"""

import os
import re
import shutil
import subprocess
import tempfile
import time
from functools import partial
from typing import Dict, Optional, Sequence, Tuple

from ..fol.frames import resolve_frame
from ..fol.nodes import And, Implies, Node
from ..fol._truth_constants import refuse_truth_constants
from ..fol.prolog_export import _quote_if_needed
from ._process import run_tool, to_wsl_path, wsl_command
from .protocol import ProverBackend, Verdict, PROVED, REFUTED, UNKNOWN, ERROR, _wsl_which

__all__ = ["NanocopBackend", "to_nanocop", "nanocop_available"]

_RESULT_RE = re.compile(
    r"is (?:a )?modal \(([^)/]+)/([^)]+)\) (Theorem|Non-Theorem)")

#: The script's name of a logic -> the kit's name of its frame.
_FRAMES = {"d": "D", "t": "T", "s4": "S4", "s5": "S5"}

#: The script's name of a domain condition -> the ``mode`` of the kit's QML route.
_QML_MODES = {"const": "constant", "cumul": "cumulative", "vary": "varying"}

#: The operators of nanoCoP-M's input language. A predicate of one of these names would be read
#: as the operator: ``'*'(a)`` and ``* a`` are one Prolog term.
_INPUT_OPERATORS = frozenset({"~", "#", "*", ",", ";", "=>", "<=>", ":", "all", "ex", "f"})

_PROLOG_VARIABLE = re.compile(r"[A-Z][A-Za-z0-9_]*")

#: Every verdict of this backend is about a modal logic.
_answer = partial(Verdict, logic="modal")


class _NameMap:
    """Injective kit→Prolog name mapping with loud collision refusal."""

    def __init__(self):
        self._forward: Dict[Tuple[str, str], str] = {}
        self._taken: Dict[str, Tuple[str, str]] = {}

    def get(self, namespace: str, kit_name: str, prolog_name: str) -> str:
        key = (namespace, kit_name)
        if key in self._forward:
            return self._forward[key]
        owner = self._taken.get(prolog_name)
        if owner is not None and owner != key:
            raise NotImplementedError(
                f"nanocop: refusing to alias — kit {namespace} '{kit_name}' "
                f"and {owner[0]} '{owner[1]}' would both render as Prolog "
                f"name '{prolog_name}'.")
        self._forward[key] = prolog_name
        self._taken[prolog_name] = key
        return prolog_name

    def variable(self, kit_name: str) -> str:
        """The Prolog variable of a bound variable: its name with the first letter raised,
        or a generated ``V1``, ``V2``, ... where that is no Prolog variable (a letter
        without an upper case) or belongs to another variable."""
        key = ("variable", kit_name)
        if key not in self._forward:
            raised = kit_name[:1].upper() + kit_name[1:]
            number = 0
            while _PROLOG_VARIABLE.fullmatch(raised) is None or raised in self._taken:
                number += 1
                raised = f"V{number}"
            self._forward[key] = raised
            self._taken[raised] = key
        return self._forward[key]


def _term(node: Node, names: _NameMap, bound: Dict[str, str]) -> str:
    cls = type(node).__name__
    if cls == "Variable":
        if node.name not in bound:
            raise ValueError(
                f"nanocop: free variable '{node.name}' — the formula must "
                "be closed.")
        return bound[node.name]
    if cls == "Constant":
        return names.get("constant", node.name, _quote_if_needed(node.name))
    if cls == "Function":
        head = names.get("function", node.name, _quote_if_needed(node.name))
        args = ", ".join(_term(a, names, bound) for a in node.args)
        return f"{head}({args})"
    raise NotImplementedError(
        f"nanocop: term node {cls!r} is outside the supported fragment.")


def _formula(node: Node, names: _NameMap, bound: Dict[str, str]) -> str:
    cls = type(node).__name__
    if cls == "Atom":
        refuse_truth_constants(
            [node], "nanocop",
            "nanoCoP-M's f(...) input language has no truth-constant syntax, so "
            "$true / $false would reach it as the name of an unrelated symbol")
        if node.predicate in ("=", "≠"):
            raise NotImplementedError(
                "nanocop: equality is not in the supported fragment "
                "(nanoCoP-M has no built-in equality handling).")
        folded = node.predicate[:1].lower() + node.predicate[1:]
        if folded in _INPUT_OPERATORS:
            raise NotImplementedError(
                f"nanocop: the predicate {node.predicate!r} would be written {folded!r}, which is "
                "an operator of nanoCoP-M's input language, quoted or not. Rename the predicate.")
        head = names.get("predicate", node.predicate, _quote_if_needed(folded))
        if not node.args:
            return head
        args = ", ".join(_term(a, names, bound) for a in node.args)
        return f"{head}({args})"
    if cls == "Not":
        return f"(~ {_formula(node.formula, names, bound)})"
    if cls == "Box":
        return f"(# {_formula(node.formula, names, bound)})"
    if cls == "Diamond":
        return f"(* {_formula(node.formula, names, bound)})"
    if cls == "And":
        return (f"({_formula(node.left, names, bound)} , "
                f"{_formula(node.right, names, bound)})")
    if cls == "Or":
        return (f"({_formula(node.left, names, bound)} ; "
                f"{_formula(node.right, names, bound)})")
    if cls == "Implies":
        return (f"({_formula(node.left, names, bound)} => "
                f"{_formula(node.right, names, bound)})")
    if cls == "Iff":
        return (f"({_formula(node.left, names, bound)} <=> "
                f"{_formula(node.right, names, bound)})")
    if cls == "Quantifier":
        # Variables go through the SAME injective map as every other name
        # class: kit 'x1' and 'X1' both raise to Prolog 'X1', which Prolog's
        # reader would unify into ONE variable.
        upper = names.variable(node.variable.name)
        keyword = "all" if node.type in ("∀", "forall") else "ex"
        new_bound = dict(bound)
        new_bound[node.variable.name] = upper
        return f"({keyword} {upper}: {_formula(node.formula, names, new_bound)})"
    raise NotImplementedError(
        f"nanocop: formula node {cls!r} is outside the supported fragment "
        "(Box/Diamond + classical connectives + plain quantifiers only).")


def to_nanocop(formula: Node, premises: Sequence[Node] = ()) -> str:
    """Render ``premises ⊨ formula`` as a nanoCoP-M problem ``f(...).``.

    Premises fold into ``(∧ premises) => formula`` first (nanoCoP-M takes
    one validity question, not an axioms/conjecture split).
    """
    goal = formula
    premises = list(premises)
    if premises:
        conj = premises[0]
        for p in premises[1:]:
            conj = And(conj, p)
        goal = Implies(conj, formula)
    names = _NameMap()
    return f"f( {_formula(goal, names, {})} ).\n"


def _discover() -> Optional[Tuple[str, bool]]:
    """``(command, use_wsl)`` for the nanocopm wrapper, or ``None``.

    The env override is read fresh on every call (never cached), so setting
    ``$UFK_NANOCOP_CMD`` mid-process repoints immediately; only the answer of
    the WSL probe is cached (:func:`~unicode_logic_kit.atp.protocol._wsl_which`).
    """
    override = os.environ.get("UFK_NANOCOP_CMD")
    if override:
        return ((override[4:], True) if override.startswith("wsl:")
                else (override, False))
    if shutil.which("nanocopm.sh"):
        return ("nanocopm.sh", False)
    path = _wsl_which("nanocopm.sh")
    return None if path is None else (path, True)


def nanocop_available() -> bool:
    """Pure discovery (env → PATH → WSL); see the module docstring."""
    return _discover() is not None


def _run_nanocop(problem: str, command: str, use_wsl: bool,
                 timeout_s: int) -> Tuple[str, int]:
    """Write the problem file, run the wrapper, return ``(output, code)``."""
    with tempfile.NamedTemporaryFile(mode="w", suffix=".ncp", delete=False,
                                     encoding="utf-8") as tmp:
        tmp.write(problem)
        path = tmp.name
    try:
        target = to_wsl_path(path) if use_wsl else path
        cmd = (wsl_command(command, target, str(timeout_s)) if use_wsl
               else [command, target, str(timeout_s)])
        result = run_tool(cmd, timeout=timeout_s + 15)
        return result.stdout + result.stderr, result.returncode
    except subprocess.TimeoutExpired:
        return "", 2
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass


def _requested_logic(frame: Optional[str], logic: Optional[str]) -> Optional[str]:
    """The script's name of the logic a call asks for, ``None`` when it asks for none.

    Raises:
        NotImplementedError: the frame is one of the kit's that the script does not know.
        ValueError: ``frame`` names no frame, or ``frame`` and ``logic`` name two.
    """
    if frame is None:
        return logic
    conditions = resolve_frame(frame)
    named = next((own for own, kit in _FRAMES.items() if resolve_frame(kit) == conditions), None)
    if named is None:
        raise NotImplementedError(
            f"nanocop: nanoCoP-M decides the frames {', '.join(_FRAMES.values())}, not {frame!r}.")
    if logic not in (None, named):
        raise ValueError(f"nanocop: frame={frame!r} and logic={logic!r} name two logics.")
    return named


class NanocopBackend(ProverBackend):
    """nanoCoP-M, opt-in, cross-checked (see the module docstring).

    Options: ``frame`` (``"D"``, ``"T"``, ``"S4"``, ``"S5"``) and ``domain`` (``"const"``,
    ``"cumul"``, ``"vary"``) say what the script must be configured for; a direct call may
    give the frame by the script's own name instead (``logic="s4"``).
    """

    name = "nanocop"
    logics = frozenset({"modal"})
    external = True
    configured_options = frozenset({"frame"})

    def available(self) -> bool:
        return nanocop_available()

    def decide(self, formula: Node, premises: Sequence[Node] = (),
               timeout: int = 10000, **options) -> Verdict:
        from .protocol import BackendUnavailable

        frame_asked = options.pop("frame", None)
        logic = options.pop("logic", None)        # d | t | s4 | s5
        domain = options.pop("domain", None)      # const | cumul | vary

        found = _discover()
        if found is None:
            raise BackendUnavailable(
                "nanocop: no nanocopm.sh found — install nanoCoP-M "
                "(http://leancop.de/nanocop-m/, needs ECLiPSe or SWI-Prolog, "
                "configure LOGIC/DOMAIN in nanocopm.sh) and set "
                "$UFK_NANOCOP_CMD to the wrapper (prefix 'wsl:' for WSL).")
        command, use_wsl = found

        try:
            logic = _requested_logic(frame_asked, logic)
        except NotImplementedError as exc:
            return _answer(UNKNOWN, self.name, reason="unsupported", detail=str(exc))
        try:
            problem = to_nanocop(formula, premises)
        except (ValueError, NotImplementedError) as exc:
            return _answer(UNKNOWN, self.name, reason="unsupported",
                           detail=str(exc))

        timeout_s = max(1, timeout // 1000)
        start = time.perf_counter()
        try:
            output, code = _run_nanocop(problem, command, use_wsl, timeout_s)
        except (OSError, RuntimeError) as exc:
            return _answer(ERROR, self.name, reason="infra",
                           detail=f"{type(exc).__name__}: {exc}")
        elapsed = time.perf_counter() - start

        match = _RESULT_RE.search(output)
        if match is None:
            if code == 2 or "Timeout" in output:
                return _answer(UNKNOWN, self.name, reason="timeout",
                               wall_time=elapsed)
            return _answer(ERROR, self.name, reason="infra", wall_time=elapsed,
                           detail="no recognisable nanoCoP-M result line: "
                                  + output.strip()[-200:])
        ran_logic, ran_domain, result = match.groups()

        # The exit code is authoritative alongside the text (the script's
        # documented contract: 0=Theorem, 1=Non-Theorem, 2=timeout). A
        # result line left in the buffer of a run that ultimately exited 2
        # is stale, not an answer (review-reproduced); a code/text mismatch
        # is an infrastructure fault, never silently resolved either way.
        if code == 2:
            return _answer(UNKNOWN, self.name, reason="timeout",
                           wall_time=elapsed,
                           detail="exit code 2 (timeout) despite a "
                                  f"'{result}' line in the buffer — the run "
                                  "did not complete; discarding the line.")
        expected_code = 0 if result == "Theorem" else 1
        if code != expected_code:
            return _answer(ERROR, self.name, reason="infra", wall_time=elapsed,
                           detail=f"nanocopm.sh printed '{result}' but "
                                  f"exited {code} (contract: "
                                  f"{expected_code}) — refusing the answer.")

        # The script's own report is authoritative about what ran; a caller
        # who requested a specific logic/domain must not get an answer from
        # a differently-configured script.
        if logic is not None and logic != ran_logic:
            return _answer(ERROR, self.name, reason="infra", wall_time=elapsed,
                           detail=f"requested logic={logic!r} but the "
                                  f"configured script ran {ran_logic!r} — "
                                  "edit LOGIC in your nanocopm.sh.")
        if domain is not None and domain != ran_domain:
            return _answer(ERROR, self.name, reason="infra", wall_time=elapsed,
                           detail=f"requested domain={domain!r} but the "
                                  f"configured script ran {ran_domain!r} — "
                                  "edit DOMAIN in your nanocopm.sh.")

        frame = _FRAMES.get(ran_logic)
        provenance = f"nanoCoP-M ({ran_logic}/{ran_domain})"
        # The propositional cross-checkers treat Quantifier nodes as opaque
        # (modal-tableau) or unsupported (kripke-enum) — review-confirmed —
        # so quantified problems route through the QML embedding instead.
        quantified = any(type(n).__name__ in ("Quantifier", "SortedQuantifier")
                         for f in [formula, *premises] for n in f.walk())

        if result == "Theorem":
            if quantified:
                # qml is asked the SAME question: the script's frame and its
                # domain condition (the Barcan formula holds with constant
                # domains and fails with varying ones). qml only ever proves,
                # so it confirms or is inconclusive.
                mode = _QML_MODES.get(ran_domain)
                check = (None if mode is None or frame is None else
                         self._cross_check("qml", formula, premises, frame,
                                           timeout, mode=mode))
                agreement = (f"confirmed (qml, {frame} with {mode} domains)"
                             if check is not None and check.status == PROVED
                             else "inconclusive (qml)")
                return _answer(PROVED, self.name, wall_time=elapsed,
                               detail=f"{provenance} Theorem; cross-check "
                                      f"{agreement}")
            check = self._cross_check("modal-tableau", formula, premises,
                                      frame, timeout)
            if check is not None and check.status == REFUTED:
                return _answer(
                    ERROR, self.name, reason="infra", wall_time=elapsed,
                    detail=f"SOUNDNESS ALARM: {provenance} says Theorem but "
                           f"modal-tableau (frame {frame}) refutes it — "
                           "refusing to answer.")
            agreement = ("confirmed" if check is not None
                         and check.status == PROVED else "inconclusive")
            return _answer(PROVED, self.name, wall_time=elapsed,
                           detail=f"{provenance} Theorem; cross-check "
                                  f"modal-tableau: {agreement}")

        # Non-Theorem: only an independent countermodel certifies REFUTED.
        if quantified:
            # kripke-enum has no quantified route (unsupported by its own
            # contract): the FO fragment has NO independent countermodel
            # source, so a quantified Non-Theorem is never vouched for.
            return _answer(UNKNOWN, self.name, reason="incomplete",
                           wall_time=elapsed,
                           detail=f"{provenance} claims Non-Theorem; the "
                                  "kit has no independent FIRST-ORDER modal "
                                  "countermodel route to certify it — "
                                  "recorded, not vouched for.")
        check = self._cross_check("kripke-enum", formula, premises, frame,
                                  timeout)
        if check is not None and check.status == REFUTED:
            return _answer(REFUTED, self.name, wall_time=elapsed,
                           countermodel=check.countermodel,
                           detail=f"{provenance} Non-Theorem; kripke-enum "
                                  "countermodel confirms")
        return _answer(UNKNOWN, self.name, reason="incomplete",
                       wall_time=elapsed,
                       detail=f"{provenance} claims Non-Theorem, but no "
                              "independent countermodel was found — the "
                              "claim is recorded, not vouched for.")

    @staticmethod
    def _cross_check(backend_name: str, formula: Node,
                     premises: Sequence[Node], frame: Optional[str],
                     timeout: int, **options):
        """Run the named kit backend on the same problem; None on any error.

        The cross-check is best-effort infrastructure: ITS failure must not
        mask nanoCoP-M's answer, only its definitive disagreement may.
        """
        from .protocol import get_backend

        try:
            if frame:
                options["frame"] = frame
            return get_backend(backend_name).decide(
                formula, list(premises), timeout=timeout, **options)
        except Exception:                                  # noqa: BLE001
            return None
