"""Entailment checking via the Twee equational theorem prover, through WSL.

`Twee <https://nick8325.github.io/twee/>`_ is a Knuth-Bendix-completion-based
prover for pure UNIT EQUALITY: every axiom and the conjecture must be a
(possibly universally quantified) equation ``s = t``, or a conjunction of
such equations — nothing else (no disjunction, no implication, no predicates
other than ``=``). This module drives Twee exactly as far as that fragment
reaches: :func:`check_entailment_twee_detailed` raises ``NotImplementedError``
naming the offending premise/conclusion for anything outside it, mirroring
:mod:`atp.vampire_entailment`'s contract for the FOL-vs-non-FOL boundary.

Twee has no native Windows build; on this machine (and presumably any other
Windows dev box following the same install recipe) it lives in WSL at
``~/.local/bin/twee`` (installed via ``ghcup``/``cabal``, Twee 2.6.1). Every
invocation therefore goes through ``wsl.exe -e bash -lc "<cmd> ..."`` by
default (``use_wsl=True``) — the ``bash -lc`` wrapper is required, not
cosmetic: invoking ``wsl.exe ~/.local/bin/twee`` directly lets the OUTER
(Windows/Git-Bash) shell expand the ``~`` before ``wsl.exe`` ever sees it,
which resolves to nonsense on the Windows side. Wrapping the whole command in
a WSL-side login shell (``bash -lc "..."``) makes WSL's own bash expand the
``~`` correctly. The command is overridable via ``$UFK_TWEE_CMD`` (defaults
to ``~/.local/bin/twee``), and ``use_wsl=False`` switches to a bare
subprocess call for a machine with a native ``twee`` on ``PATH`` (e.g. a
Linux/macOS host) — the same ``use_wsl`` toggle :mod:`atp.vampire_entailment`
uses for Vampire, just defaulted the other way since Twee's only known
install on THIS kit's dev machines is the WSL one.

Windows temp-file paths are translated to their WSL ``/mnt/...`` form via
``wslpath``, as for every tool that is reached through WSL.

Every run passes ``--quiet`` (Twee's own flag: "Only print essential
information"). This is not just cosmetic either — WITHOUT it, Twee's stdout
opens with a restated/flattened echo of the input problem and a running
completion trace ("Here is the input problem: ... 1. f(a) -> f5 ...") before
the actual result, which is irrelevant noise for parsing; ``--quiet`` was
verified live to produce exactly the axiom/lemma/goal/proof text documented
below and nothing else.

Observed output shapes (every one below was produced by a real ``twee
--quiet`` run on this machine, Twee 2.6.1, and is what
:func:`parse_twee_proof` is built to read — anything else raises
``ValueError``, never a guess):

1. **Theorem, no lemmas** (input ``![X]: f(f(X)) = X`` proving
   ``f(f(f(f(a)))) = a``)::

       The conjecture is true! Here is a proof.

       Axiom 1 (a): f(f(X)) = X.

       Goal 1 (g): f(f(f(f(a)))) = a.
       Proof:
         f(f(f(f(a))))
       = { by axiom 1 (a) }
         f(f(a))
       = { by axiom 1 (a) }
         a

       RESULT: Theorem (the conjecture is true).

   The opening banner line is fixed and always present on a Theorem run —
   even under ``--quiet`` ("only print ESSENTIAL information" apparently
   includes it); :func:`parse_twee_proof` requires it verbatim before the
   axiom block.

2. **Theorem with a lemma, and a reverse-direction (``R->L``) step**
   (left-group axioms proving right-identity; banner line omitted below for
   brevity — see shape 1 for where it goes)::

       Axiom 1 (left_id): mult(e, X) = X.
       Axiom 2 (left_inv): mult(inv(X), X) = e.
       Axiom 3 (assoc): mult(mult(X, Y), Z) = mult(X, mult(Y, Z)).

       Lemma 4: mult(inv(X), mult(X, Y)) = Y.
       Proof:
         mult(inv(X), mult(X, Y))
       = { by axiom 3 (assoc) R->L }
         mult(mult(inv(X), X), Y)
       = { by axiom 2 (left_inv) }
         mult(e, Y)
       = { by axiom 1 (left_id) }
         Y

       Goal 1 (right_id): mult(x, e) = x.
       Proof:
         mult(x, e)
       = { by lemma 4 R->L }
         mult(inv(inv(x)), mult(inv(x), mult(x, e)))
       = { by lemma 4 }
         mult(inv(inv(x)), e)
       = { by axiom 2 (left_inv) R->L }
         mult(inv(inv(x)), mult(inv(x), x))
       = { by lemma 4 }
         x

       RESULT: Theorem (the conjecture is true).

   Grammar notes distilled from this and further examples (``inv(inv(X))=X``
   needing 2 chained lemma applications with mixed directions; a 2-variable
   commutation goal; a 3-conjunct tupled goal; see ``tests/test_twee.py``
   for the exact captured texts used as fixtures):

   * A citation is either ``{ by axiom N (name) }`` or ``{ by lemma N }``
     (lemmas are NEVER named in a citation — only axioms carry a ``(name)``,
     because that name is the one WE assigned when generating the TPTP
     problem, see :func:`_generate_twee_input`), optionally suffixed
     ``R->L`` (apply the equation right-to-left).
   * Axiom variables print in a CANONICAL ``X``/``Y``/``Z``... scheme, NOT
     the original source names — verified by feeding an axiom variable named
     ``V`` and seeing it echoed as ``X``. A goal's variables, by contrast,
     are Skolemized to a FRESH constant that is the ORIGINAL bound-variable
     letter, lowercased (``W`` in the conjecture prints as ``w`` in the Goal
     line and its proof) — this is why axioms are matched to the caller's
     original premises up to alpha-equivalence (a name-blind bijection
     check, see :mod:`atp.twee_check`), while goal variables are matched
     structurally instead of by any assumed naming convention.
   * Only axioms actually USED in the proof are listed in the header block —
     an irrelevant extra axiom is silently omitted, so axiom numbers in the
     proof are a purely LOCAL indexing scheme, unrelated to the caller's
     premise-list position; :func:`_generate_twee_input` names every axiom
     ``premise_<i>`` (1-based, matching the caller's premise list) precisely
     so the checker can still recover which original premise a citation
     means, regardless of Twee's renumbering/omission.
   * A premise that is a top-level conjunction of equations gets clausified
     by Twee into one clause per conjunct (a ground conjunct that repeats an
     earlier one is dropped); the clauses are named ``premise_<i>``,
     ``premise_<i>_1``, ``premise_<i>_2``, ... but NOT in the order of the
     source: Twee numbers them in an order of its own (measured, Twee 2.6.1:
     for ``aa = bb ∧ ∀x ff(x) = x`` the clause ``ff(X) = X`` is
     ``premise_1`` and ``aa = bb`` is ``premise_1_1``; for ``aa = bb ∧ aa = bb
     ∧ cc = dd`` the clause ``cc = dd`` is ``premise_1_1``). A name therefore
     tells which PREMISE a clause comes from and nothing more, and
     :mod:`atp.twee_check` decides which conjunct of that premise a restated
     axiom is by what it says.
   * A conjunctive CONCLUSION is encoded by Twee as a single equation
     between ``tuple(...)`` applications: ``![X]: (P(X)) & (Q(X))`` proves
     as ``Goal 1 (goal): tuple(P(sk1), Q(sk2)) = tuple(true, true)``-shaped
     (schematically) — and, importantly, each conjunct receives an
     INDEPENDENT fresh Skolem constant even when the conjuncts share a
     source variable name (verified: a 2-conjunct goal over a shared ``X``
     Skolemized to ``x2`` in the first slot and ``x`` in the second) — sound,
     since ``∀X.(P(X)∧Q(X))`` is equivalent to ``(∀X.P(X))∧(∀X.Q(X))``, two
     independent universal claims. A single-conjunct conclusion is NEVER
     tuple-wrapped.

3. **CounterSatisfiable** (the conjecture does not follow) — with
   ``--quiet``, this is the ENTIRE output, no axiom/proof text at all::

       RESULT: CounterSatisfiable (the conjecture is false).

   (Likewise ``Satisfiable``/``Unsatisfiable`` for an axiom-only problem
   with no conjecture — out of scope for this module, which always emits
   exactly one conjecture, but confirmed live for documentation.)

4. **GaveUp** — Twee's own resource budget (``--max-time``, ``--max-cps``,
   etc. — none of which this module passes by default, so this is only
   reachable if a caller forwards such a flag) was exhausted before
   completion could decide the problem either way::

       RESULT: GaveUp (couldn't solve the problem).

5. **No RESULT line at all** — a genuine subprocess timeout (Twee's own
   resource limits are UNLIMITED by default, so an undecided problem just
   runs forever until this module's own ``timeout`` kills the process; the
   partial stdout at that point, if any, is empty since Twee buffers its
   report until the very end), or a Twee-side parse/usage error (printed to
   STDERR with a non-zero exit and nothing on stdout — verified live with a
   malformed conjecture). Both come back as ``status="Unknown"`` from
   :func:`check_entailment_twee_detailed`; ``result["timed_out"]``
   distinguishes the two.

**One name at two arities.** The kit reads a name used at two arities (the constant
``ff`` and the unary function ``ff(x)``, or ``ff(x)`` and ``ff(x, y)``) as two symbols,
and so does every prover the TPTP writer feeds but Twee, which types a symbol by its name
alone and stops with ``Type mismatch in term 'ff': Constant ff has arity 1 but was applied
to 0 arguments`` (measured, Twee 2.6.1). So :func:`check_entailment_twee_detailed` writes
each arity but the first of such a name under a name of its own, one that no symbol of the
problem has (:func:`_separate_arities`), and hands everything Twee prints back under the
name the caller used: the parsed proof and the text of ``raw_output`` speak of the problem
as it was asked, and the proof checker compares it with the caller's own premises.

Public API: :func:`twee_available`, :func:`check_entailment_twee_detailed`,
the proof data classes (:class:`TweeEquation`, :class:`TweeCitation`,
:class:`TweeChain`, :class:`TweeAxiom`, :class:`TweeLemma`, :class:`TweeGoal`,
:class:`TweeProof`), and :func:`parse_twee_proof`.
"""

import os
import re
import shlex
import subprocess
import tempfile
from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Tuple

from ..fol._fol_nodes import _numeral_from_text
from ..fol._identifiers import symbol_names
from ..fol.nodes import (
    Atom, And, Constant, Function, Measure, Node, Number, Quantifier, SortedConstant, Variable,
)
from ._ascii_names import reverse_map_text
from ._process import run_tool, to_wsl_path as _to_wsl_path
from ._tptp_problem import TptpNameMap, apply_reverse_tptp, generate_tptp_problem_with_mapping

__all__ = [
    "twee_available", "check_entailment_twee_detailed",
    "TweeEquation", "TweeCitation", "TweeChain",
    "TweeAxiom", "TweeLemma", "TweeGoal", "TweeProof",
    "parse_twee_proof", "reverse_map_twee_proof",
]

_DEFAULT_TWEE_CMD = "~/.local/bin/twee"


def _twee_cmd(explicit: Optional[str]) -> str:
    """Resolve the command used to invoke Twee: explicit arg > ``$UFK_TWEE_CMD`` > default."""
    return explicit or os.environ.get("UFK_TWEE_CMD") or _DEFAULT_TWEE_CMD


# ---------------------------------------------------------------------------
# The equational fragment
# ---------------------------------------------------------------------------

def _is_equational(node: Node) -> bool:
    """True iff ``node`` is a (forall-closed) equation or conjunction of equations.

    Twee decides unit equality only: an ``Atom`` with predicate ``"="`` and
    exactly two arguments, universally quantified any number of times
    (``∀``/``forall`` — an ``∃`` or any other quantifier is out of fragment),
    and/or conjoined with ``And``. Anything else (disjunction, negation,
    implication, a non-``=`` predicate, a modal/second-order/substructural
    node, ...) is not.
    """
    if isinstance(node, Quantifier):
        return node.type in ("forall", "∀") and _is_equational(node.formula)
    if isinstance(node, And):
        return _is_equational(node.left) and _is_equational(node.right)
    if isinstance(node, Atom):
        return node.predicate == "=" and len(node.args) == 2
    return False


def _require_equational(node: Node, role: str) -> None:
    """Raise ``NotImplementedError`` naming ``role`` if ``node`` is not equational."""
    if not _is_equational(node):
        raise NotImplementedError(
            f"twee: {role} is outside the equational fragment Twee decides — "
            f"every premise and the conclusion must be a (forall-closed) "
            f"equation `s = t` or a conjunction of such equations, got "
            f"{role}={node.to_unicode_str()!r}")


# ---------------------------------------------------------------------------
# TPTP problem generation
# ---------------------------------------------------------------------------

def _generate_twee_input(premises: List[Node], conclusion: Node) -> str:
    """Build a TPTP ``fof`` problem string, one axiom per premise plus one conjecture.

    A thin wrapper over the shared :func:`atp._tptp_problem.generate_tptp_problem`
    (also used by :mod:`atp.vampire_entailment` and :mod:`atp.eprover_backend`,
    which build the identical problem shape; this module calls its sibling
    :func:`atp._tptp_problem.generate_tptp_problem_with_mapping`, which writes the
    same text and also returns the name map): each premise becomes
    ``fof(premise_<i>, axiom, <tptp>).`` (1-based) and the conclusion becomes
    ``fof(goal, conjecture, <tptp>).``. The ``premise_<i>`` naming is not
    cosmetic here — it is the anchor :mod:`atp.twee_check` uses to recover
    which original premise an axiom citation in Twee's proof refers to (see
    the module docstring's naming-scheme notes). ``generate_tptp_problem``'s
    cross-formula symbol-collision guard can raise ``NotImplementedError``
    before any TPTP text is produced — see ``_tptp_problem``'s module
    docstring. A name used at two arities is written as one name per arity
    first (:func:`_separate_arities`), so that Twee reads each as the symbol it is.
    """
    problem, _name_map, _restore = _twee_problem(premises, conclusion)
    return problem


def _symbol_arities(formulas: List[Node]) -> Dict[str, List[int]]:
    """Every arity each function/constant name of ``formulas`` is used at, in the order the
    arities first occur (a constant, a sorted constant and a function of no arguments are
    the symbol of their name at arity 0; a :class:`~unicode_logic_kit.fol.nodes.Measure` is
    the binary function ``measure``)."""
    arities: Dict[str, List[int]] = {}
    for formula in formulas:
        for node in formula.walk():
            if isinstance(node, Function):
                name, arity = node.name, len(node.args)
            elif isinstance(node, (Constant, SortedConstant)):
                name, arity = node.name, 0
            elif isinstance(node, Measure):
                name, arity = "measure", 2
            else:
                continue
            seen = arities.setdefault(name, [])
            if arity not in seen:
                seen.append(arity)
    return arities


def _rename_by_arity(node: Node, table: Dict[Tuple[str, int], str]) -> Node:
    """``node`` with every function/constant ``(name, arity)`` found in ``table`` written as
    the name ``table`` gives it. Everything else is rebuilt equal; a function of no arguments
    that is renamed is the constant of its new name."""
    if isinstance(node, (Variable, Number)):
        return node
    if isinstance(node, Function):
        args = tuple(_rename_by_arity(a, table) for a in node.args)
        new = table.get((node.name, len(args)))
        if not args:
            return node if new is None else Constant(new)
        return Function(node.name if new is None else new, args)
    if isinstance(node, Constant):
        new = table.get((node.name, 0))
        return node if new is None else Constant(new)
    if isinstance(node, SortedConstant):
        new = table.get((node.name, 0))
        return node if new is None else SortedConstant(new, node.sort)
    if isinstance(node, Measure) and ("measure", 2) in table:
        return Function(table[("measure", 2)], (_rename_by_arity(node.entity, table),
                                                _rename_by_arity(node.dimension, table)))
    return node.map_children(lambda child: _rename_by_arity(child, table))


def _separate_arities(formulas: List[Node]) -> Tuple[List[Node], Dict[str, str]]:
    """``formulas`` with each name that is used at more than one arity written as one name per
    arity, and the table that undoes it.

    The kit reads the constant ``ff`` and the unary function ``ff(x)`` as two symbols
    (the problem writer writes them so, and so do Vampire, E, Z3 and Prover9), and Twee
    reads one: it types a symbol by its name and stops on ``ff`` and ``ff(X)`` in one
    problem. The first arity in which a name occurs (premises in order, then the
    conclusion) keeps it; every other arity is written under a name minted for it, which
    is fresh against EVERY name of the problem, of every kind and in every spelling that
    differs from another only in case (TPTP reads ``Ff`` and ``ff`` as one word). That is
    a renaming of one symbol to another that is not in the problem, which changes no
    question asked of it. A minted name is ``sym_arity<n>`` (``sym_arity<n>_<i>`` when
    that is taken): an ASCII word that starts with a lower-case letter whatever the name
    it stands for, so the problem writer leaves it as it is and Twee prints it as
    written. Returns ``(formulas, restore)`` where ``restore`` maps each
    minted name to the name it stands for, to apply to whatever Twee prints; a problem
    without such a name comes back as the very same list and an empty table.
    """
    clashing = {name: seen for name, seen in _symbol_arities(formulas).items() if len(seen) > 1}
    if not clashing:
        return formulas, {}
    taken = set(symbol_names(*formulas, fold=str.casefold))
    table: Dict[Tuple[str, int], str] = {}
    restore: Dict[str, str] = {}
    for name in sorted(clashing):
        for arity in clashing[name][1:]:
            candidate = f"sym_arity{arity}"
            index = 1
            while candidate.casefold() in taken:
                candidate = f"sym_arity{arity}_{index}"
                index += 1
            taken.add(candidate.casefold())
            table[(name, arity)] = candidate
            restore[candidate] = name
    return [_rename_by_arity(f, table) for f in formulas], restore


def _twee_problem(premises: List[Node], conclusion: Node) -> Tuple[str, TptpNameMap, Dict[str, str]]:
    """The problem text handed to Twee, the writer's name map and the table of the names
    :func:`_separate_arities` minted (empty for nearly every problem)."""
    formulas, restore = _separate_arities(list(premises) + [conclusion])
    problem, name_map = generate_tptp_problem_with_mapping(formulas[:-1], formulas[-1])
    return problem, name_map, restore


# ---------------------------------------------------------------------------
# Process plumbing (WSL by default — see module docstring)
# ---------------------------------------------------------------------------

def _spawn_twee(input_str: str, timeout: int, use_wsl: bool,
                twee_cmd: Optional[str]) -> Tuple[str, str, bool]:
    """Write the TPTP problem to a temp file, run Twee, return ``(stdout, stderr, timed_out)``.

    With ``use_wsl=True`` (the default), Twee is invoked as
    ``wsl.exe -e bash -lc "<cmd> --quiet <wsl-path>"`` (the path quoted for
    the shell where it needs it) — the ``bash -lc``
    wrapper is required so WSL's own shell (not the Windows/Git-Bash caller)
    expands a leading ``~`` in ``<cmd>`` (see module docstring). With
    ``use_wsl=False``, ``<cmd>`` is invoked as a bare subprocess with the
    Windows temp path directly (for a native, non-WSL Twee).

    A subprocess timeout is swallowed into ``timed_out=True`` (stdout/stderr
    both ``""``), matching :mod:`atp.vampire_entailment`'s convention; any
    other error (e.g. ``FileNotFoundError`` for ``wsl.exe`` itself missing)
    propagates. The temp file is always removed.
    """
    cmd = _twee_cmd(twee_cmd)
    with tempfile.NamedTemporaryFile(mode="w", suffix=".p", delete=False,
                                     encoding="utf-8") as temp_file:
        temp_file.write(input_str)
        temp_filename = temp_file.name

    try:
        if use_wsl:
            wsl_path = _to_wsl_path(temp_filename)
            full_command = f"{cmd} --quiet {shlex.quote(wsl_path)}"
            command = ["wsl.exe", "-e", "bash", "-lc", full_command]
        else:
            command = [cmd, "--quiet", temp_filename]
        result = run_tool(command, timeout=timeout)
        return result.stdout, result.stderr, False
    except subprocess.TimeoutExpired:
        return "", "", True
    finally:
        try:
            os.unlink(temp_filename)
        except OSError:
            pass


def twee_available(use_wsl: bool = True, twee_cmd: Optional[str] = None) -> bool:
    """``True`` iff a Twee binary responds to ``--version`` (cheap; no caching).

    Discovery: ``twee_cmd`` argument > ``$UFK_TWEE_CMD`` > ``~/.local/bin/twee``
    (see :func:`_twee_cmd`). With ``use_wsl=True`` (the default) the check runs
    ``wsl.exe -e bash -lc "<cmd> --version"``; any failure (no ``wsl.exe``, no
    WSL distro, the command not found inside WSL, ...) is swallowed to
    ``False`` — pure discovery, never raises. Twee prints ``--version`` to
    STDERR, not stdout (verified live), so both streams are checked.
    """
    cmd = _twee_cmd(twee_cmd)
    try:
        if use_wsl:
            command = ["wsl.exe", "-e", "bash", "-lc", f"{cmd} --version"]
        else:
            command = [cmd, "--version"]
        result = run_tool(command, timeout=20)
        combined = (result.stdout + result.stderr).lower()
        return result.returncode == 0 and "twee version" in combined
    except Exception:   # noqa: BLE001 - any failure means "not available"
        return False


# ---------------------------------------------------------------------------
# Term parsing (Twee's own printed syntax: NAME or NAME(arg, arg, ...))
# ---------------------------------------------------------------------------

_TOKEN_RE = re.compile(r"\s*([A-Za-z_$][A-Za-z0-9_$]*|-?\d+(?:\.\d+)?|[(),])")


def _tokenize(text: str) -> List[str]:
    """Tokenize a Twee-printed term into identifiers, numbers, and ``( ) ,``."""
    tokens = []
    pos = 0
    while pos < len(text):
        m = _TOKEN_RE.match(text, pos)
        if not m:
            if text[pos:].strip() == "":
                break
            raise ValueError(f"twee term parser: unrecognised text at {text[pos:]!r} in {text!r}")
        tokens.append(m.group(1))
        pos = m.end()
    return tokens


def _parse_term(text: str) -> Node:
    """Parse one Twee-printed term into a kit term ``Node``.

    An identifier starting with an uppercase letter is a :class:`Variable`
    (Twee's own convention for axiom/lemma rewrite variables, e.g. ``X``);
    any other identifier is a :class:`Constant` (no args) or :class:`Function`
    (parenthesised, comma-space-separated args, e.g. ``mult(inv(X), Y)``); a
    bare numeral is a :class:`Number`. Raises ``ValueError`` for anything that
    does not parse as exactly one such term (trailing tokens, unbalanced
    parens, ...) — this is the boundary past which the module refuses to
    guess, per the "anything unrecognised raises" contract.
    """
    tokens = _tokenize(text)
    if not tokens:
        raise ValueError(f"twee term parser: empty term text {text!r}")
    pos = [0]

    def _peek() -> Optional[str]:
        return tokens[pos[0]] if pos[0] < len(tokens) else None

    def _numeric(tok: str) -> bool:
        return re.fullmatch(r"-?\d+(?:\.\d+)?", tok) is not None

    def parse_one() -> Node:
        tok = _peek()
        if tok is None:
            raise ValueError(f"twee term parser: unexpected end of term in {text!r}")
        if _numeric(tok):
            pos[0] += 1
            return Number(_numeral_from_text(tok))
        if tok in "(),":
            raise ValueError(f"twee term parser: unexpected {tok!r} in {text!r}")
        name = tok
        pos[0] += 1
        if _peek() == "(":
            pos[0] += 1
            args = [parse_one()]
            while _peek() == ",":
                pos[0] += 1
                args.append(parse_one())
            if _peek() != ")":
                raise ValueError(f"twee term parser: unbalanced parentheses in {text!r}")
            pos[0] += 1
            return Function(name, args)
        if name[0].isupper():
            return Variable(name)
        return Constant(name)

    result = parse_one()
    if pos[0] != len(tokens):
        raise ValueError(f"twee term parser: trailing tokens after a complete term in {text!r}")
    return result


def _split_equation(text: str) -> Tuple[str, str]:
    """Split a header's ``"lhs = rhs"`` text on the (sole) top-level ``" = "``."""
    if " = " not in text:
        raise ValueError(f"twee proof parser: expected 'lhs = rhs', got {text!r}")
    lhs, rhs = text.split(" = ", 1)
    return lhs, rhs


# ---------------------------------------------------------------------------
# Parsed-proof data model
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TweeEquation:
    """One equation as Twee restates it: ``lhs = rhs`` (both kit term Nodes)."""

    lhs: Node
    rhs: Node

    def to_dict(self) -> dict:
        return {"lhs": self.lhs.to_dict(), "rhs": self.rhs.to_dict()}


@dataclass(frozen=True)
class TweeCitation:
    """One ``{ by axiom N (name) [R->L] }`` / ``{ by lemma N [R->L] }`` citation.

    ``name`` is the axiom's ``(name)`` (always present for ``kind="axiom"``,
    always ``None`` for ``kind="lemma"`` — lemmas are never named in Twee's
    own citations). ``reversed`` is ``True`` iff the citation carries the
    ``R->L`` suffix (apply the equation right-to-left).
    """

    kind: str
    number: int
    name: Optional[str]
    reversed: bool = False

    def __post_init__(self):
        if self.kind not in ("axiom", "lemma"):
            raise ValueError(f"TweeCitation: kind must be 'axiom' or 'lemma', got {self.kind!r}")

    def to_dict(self) -> dict:
        return {"kind": self.kind, "number": self.number, "name": self.name,
                "reversed": self.reversed}


@dataclass(frozen=True)
class TweeChain:
    """A rewrite chain: ``terms[0]`` rewritten step by step down to ``terms[-1]``.

    ``len(terms) == len(citations) + 1`` — ``citations[i]`` justifies the step
    from ``terms[i]`` to ``terms[i+1]``.
    """

    terms: Tuple[Node, ...]
    citations: Tuple[TweeCitation, ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "terms", tuple(self.terms))
        object.__setattr__(self, "citations", tuple(self.citations))
        if len(self.terms) != len(self.citations) + 1:
            raise ValueError(
                f"TweeChain: {len(self.terms)} terms need exactly "
                f"{max(len(self.terms) - 1, 0)} citations, got {len(self.citations)}")

    def to_dict(self) -> dict:
        return {"terms": [t.to_dict() for t in self.terms],
                "citations": [c.to_dict() for c in self.citations]}


@dataclass(frozen=True)
class TweeAxiom:
    """One ``Axiom N (name): lhs = rhs.`` header line."""

    number: int
    name: str
    equation: TweeEquation

    def to_dict(self) -> dict:
        return {"number": self.number, "name": self.name, "equation": self.equation.to_dict()}


@dataclass(frozen=True)
class TweeLemma:
    """One ``Lemma N: lhs = rhs.`` block with its own ``Proof:`` chain."""

    number: int
    equation: TweeEquation
    chain: TweeChain

    def to_dict(self) -> dict:
        return {"number": self.number, "equation": self.equation.to_dict(),
                "chain": self.chain.to_dict()}


@dataclass(frozen=True)
class TweeGoal:
    """The (single, always-last) ``Goal N (name): lhs = rhs.`` block."""

    number: int
    name: str
    equation: TweeEquation
    chain: TweeChain

    def to_dict(self) -> dict:
        return {"number": self.number, "name": self.name,
                "equation": self.equation.to_dict(), "chain": self.chain.to_dict()}


@dataclass(frozen=True)
class TweeProof:
    """A full parsed Twee ``Theorem`` proof: the used axioms, lemmas, then the goal."""

    axioms: Tuple[TweeAxiom, ...] = ()
    lemmas: Tuple[TweeLemma, ...] = ()
    goal: TweeGoal = None

    def __post_init__(self):
        object.__setattr__(self, "axioms", tuple(self.axioms))
        object.__setattr__(self, "lemmas", tuple(self.lemmas))
        if self.goal is None:
            raise ValueError("TweeProof: goal is required")

    def to_dict(self) -> dict:
        return {"axioms": [a.to_dict() for a in self.axioms],
                "lemmas": [l.to_dict() for l in self.lemmas],
                "goal": self.goal.to_dict()}


# ---------------------------------------------------------------------------
# Proof parser
# ---------------------------------------------------------------------------

_AXIOM_RE = re.compile(r"^Axiom (\d+) \(([^)]*)\): (.+)\.$")
_LEMMA_RE = re.compile(r"^Lemma (\d+): (.+)\.$")
_GOAL_RE = re.compile(r"^Goal (\d+) \(([^)]*)\): (.+)\.$")
_CITATION_RE = re.compile(r"^= \{ by (axiom|lemma) (\d+)(?: \(([^)]*)\))?( R->L)? \}$")
_RESULT_RE = re.compile(r"^RESULT: (\S+) \(.*\)\.$")


def _extract_result_status(stdout: str) -> Optional[str]:
    """Return Twee's ``RESULT: <Status> (...)`` token, or ``None`` if absent.

    Only the last non-blank line is checked (that is always where ``RESULT:``
    lives in every observed shape) — a stray line elsewhere that happens to
    start with ``RESULT:`` (not observed, never generated by Twee) is not
    treated as the verdict.
    """
    lines = [ln for ln in stdout.splitlines() if ln.strip()]
    if not lines:
        return None
    m = _RESULT_RE.match(lines[-1].strip())
    return m.group(1) if m else None


def _parse_chain(lines: List[str], idx: int) -> Tuple[TweeChain, int]:
    """Parse a ``Proof:``-following rewrite chain starting at ``lines[idx]``.

    Returns ``(chain, next_idx)`` where ``next_idx`` is the first line after
    the chain (a blank line, a new header, or end of input).
    """
    if idx >= len(lines) or not lines[idx].startswith("  "):
        raise ValueError(f"twee proof parser: expected an indented term line, got {lines[idx:idx+1]!r}")
    terms = [_parse_term(lines[idx][2:].strip())]
    idx += 1
    citations: List[TweeCitation] = []
    while idx < len(lines) and lines[idx].strip():
        cm = _CITATION_RE.match(lines[idx])
        if not cm:
            break
        kind, number, name, rev = cm.group(1), int(cm.group(2)), cm.group(3), cm.group(4) is not None
        if kind == "axiom" and name is None:
            raise ValueError(f"twee proof parser: axiom citation missing its (name): {lines[idx]!r}")
        if kind == "lemma" and name is not None:
            raise ValueError(f"twee proof parser: lemma citation must not carry a (name): {lines[idx]!r}")
        citations.append(TweeCitation(kind, number, name, rev))
        idx += 1
        if idx >= len(lines) or not lines[idx].startswith("  "):
            raise ValueError(f"twee proof parser: expected an indented term line after a citation, "
                             f"got {lines[idx:idx+1]!r}")
        terms.append(_parse_term(lines[idx][2:].strip()))
        idx += 1
    return TweeChain(tuple(terms), tuple(citations)), idx


def parse_twee_proof(stdout: str) -> Optional[TweeProof]:
    """Parse Twee's ``--quiet`` stdout into a :class:`TweeProof`, or ``None``.

    Returns ``None`` whenever the ``RESULT`` is not ``Theorem`` (Twee's
    ``--quiet`` output for ``CounterSatisfiable``/``Satisfiable``/etc. is just
    the bare ``RESULT:`` line — nothing to parse — see the module docstring's
    shape 3). Raises ``ValueError`` when ``RESULT`` IS ``Theorem`` but the
    surrounding text does not match the grammar distilled in the module
    docstring (shapes 1-2) — never silently produces a partial/guessed proof.
    """
    if _extract_result_status(stdout) != "Theorem":
        return None

    lines = [ln.rstrip() for ln in stdout.splitlines()]
    idx = 0

    # Every observed Theorem run opens with this fixed banner line (even
    # under --quiet — verified live; it is the one piece of "essential
    # information" --quiet does not suppress) followed by a blank line.
    if idx >= len(lines) or lines[idx] != "The conjecture is true! Here is a proof.":
        raise ValueError(
            f"twee proof parser: expected the 'conjecture is true' banner line, "
            f"got {lines[idx:idx + 1]!r}")
    idx += 1
    while idx < len(lines) and not lines[idx].strip():
        idx += 1

    axioms: List[TweeAxiom] = []
    while idx < len(lines) and lines[idx].strip():
        m = _AXIOM_RE.match(lines[idx])
        if not m:
            break
        number, name, eq_text = int(m.group(1)), m.group(2), m.group(3)
        lhs_text, rhs_text = _split_equation(eq_text)
        axioms.append(TweeAxiom(number, name,
                                TweeEquation(_parse_term(lhs_text), _parse_term(rhs_text))))
        idx += 1
    while idx < len(lines) and not lines[idx].strip():
        idx += 1

    lemmas: List[TweeLemma] = []
    goal: Optional[TweeGoal] = None
    while idx < len(lines):
        if not lines[idx].strip():
            idx += 1
            continue
        if _RESULT_RE.match(lines[idx]):
            # The trailing RESULT line is a natural terminator, not a
            # Lemma/Goal header — reached here only for a malformed proof
            # that has no Goal block at all (see the "no Goal block" check
            # below); the RESULT's own status was already read separately.
            break
        m_lemma = _LEMMA_RE.match(lines[idx])
        m_goal = _GOAL_RE.match(lines[idx])
        if m_lemma:
            number, eq_text = int(m_lemma.group(1)), m_lemma.group(2)
            lhs_text, rhs_text = _split_equation(eq_text)
            equation = TweeEquation(_parse_term(lhs_text), _parse_term(rhs_text))
            idx += 1
            if idx >= len(lines) or lines[idx].strip() != "Proof:":
                raise ValueError(f"twee proof parser: expected 'Proof:' after Lemma {number}")
            idx += 1
            chain, idx = _parse_chain(lines, idx)
            lemmas.append(TweeLemma(number, equation, chain))
        elif m_goal:
            number, name, eq_text = int(m_goal.group(1)), m_goal.group(2), m_goal.group(3)
            lhs_text, rhs_text = _split_equation(eq_text)
            equation = TweeEquation(_parse_term(lhs_text), _parse_term(rhs_text))
            idx += 1
            if idx >= len(lines) or lines[idx].strip() != "Proof:":
                raise ValueError(f"twee proof parser: expected 'Proof:' after Goal {number}")
            idx += 1
            chain, idx = _parse_chain(lines, idx)
            goal = TweeGoal(number, name, equation, chain)
            break   # the goal is always the last block Twee prints
        else:
            raise ValueError(
                f"twee proof parser: expected a Lemma/Goal header, got {lines[idx]!r}")

    if goal is None:
        raise ValueError("twee proof parser: RESULT was Theorem but no Goal block was found")

    return TweeProof(tuple(axioms), tuple(lemmas), goal)


# ---------------------------------------------------------------------------
# Rückweg: translate a parsed TweeProof's terms back to kit-level names.
# ---------------------------------------------------------------------------

def _map_proof_terms(proof: TweeProof, fn: Callable[[Node], Node]) -> TweeProof:
    """``proof`` with ``fn`` applied to every term of it (the two sides of each axiom, lemma
    and goal equation and every term of every chain); numbers, names and citations stay."""
    def equation(eq: TweeEquation) -> TweeEquation:
        return TweeEquation(fn(eq.lhs), fn(eq.rhs))

    def chain(c: TweeChain) -> TweeChain:
        return TweeChain(tuple(fn(t) for t in c.terms), c.citations)

    return TweeProof(
        tuple(TweeAxiom(a.number, a.name, equation(a.equation)) for a in proof.axioms),
        tuple(TweeLemma(l.number, equation(l.equation), chain(l.chain)) for l in proof.lemmas),
        TweeGoal(proof.goal.number, proof.goal.name, equation(proof.goal.equation),
                 chain(proof.goal.chain)))


def _restore_term_names(term: Node, restore: Dict[str, str]) -> Node:
    """``term`` with every function/constant name that ``restore`` maps written as the name it
    maps to (see :func:`_separate_arities`)."""
    if isinstance(term, Function):
        args = tuple(_restore_term_names(a, restore) for a in term.args)
        return Function(restore.get(term.name, term.name), args)
    if isinstance(term, Constant):
        return Constant(restore.get(term.name, term.name))
    return term


def reverse_map_twee_proof(proof: TweeProof, mapping: TptpNameMap) -> TweeProof:
    """Rewrite every term in ``proof`` from the sanitised TPTP-ASCII function/
    constant names :func:`atp._tptp_problem.generate_tptp_problem_with_mapping`
    chose back to the original kit-level names (see
    :func:`atp._tptp_problem.apply_reverse_tptp`).

    Twee's equational fragment only ever uses ``=`` as a predicate (excluded
    from renaming to begin with — see :mod:`atp._tptp_problem`'s module
    docstring), so only function/constant names can ever have been
    sanitised here; ``apply_reverse_tptp`` is reused as-is (it simply never
    hits its ``Atom`` branch on a bare term). Axiom/lemma/goal NUMBERS and
    axiom NAMES (Twee's own local proof-step indexing, and the
    ``premise_<i>`` names this module itself assigned — see
    :func:`_generate_twee_input`) are not symbol names and are left alone.
    """
    return _map_proof_terms(proof, lambda term: apply_reverse_tptp(term, mapping))


# ---------------------------------------------------------------------------
# Public entry point
# ---------------------------------------------------------------------------

def check_entailment_twee_detailed(premises: List[Node], conclusion: Node,
                                   timeout: int = 30, use_wsl: bool = True,
                                   twee_cmd: Optional[str] = None) -> dict:
    """Run Twee on ``premises ⊨ conclusion`` and return its status, output, and proof.

    Both ``premises`` and ``conclusion`` must be in Twee's equational
    fragment (see :func:`_is_equational`) — anything else raises
    ``NotImplementedError`` naming the offender, BEFORE any subprocess is
    spawned (same contract as :func:`atp.vampire_entailment
    .check_entailment_vampire_detailed`). Problem generation additionally
    refuses (also ``NotImplementedError``, also before any subprocess) if
    two distinct function/constant names would fold to the same TPTP
    identifier — see :mod:`atp._tptp_problem`'s module docstring; ``=`` is
    the only predicate this fragment ever uses, and it is excluded from that
    check entirely (see the same docstring), so only a function/constant
    collision can occur here.

    Args:
        premises: equational premise formulas.
        conclusion: the equational conclusion formula.
        timeout: seconds to allow the Twee process before giving up (a
            subprocess timeout, not one of Twee's own ``--max-*`` flags,
            which this function never passes).
        use_wsl: drive Twee through WSL (default ``True`` — see module
            docstring); ``False`` for a native, non-WSL Twee on ``PATH``.
        twee_cmd: override the Twee command/path (default: ``$UFK_TWEE_CMD``,
            else ``~/.local/bin/twee``).

    Returns:
        A dict with:

        * ``status``: Twee's own ``RESULT:`` token verbatim (``"Theorem"``,
          ``"CounterSatisfiable"``, ``"GaveUp"``, ``"Satisfiable"``,
          ``"Unsatisfiable"``, ...), or ``"Unknown"`` when no ``RESULT:``
          line was found at all (a subprocess timeout, or a Twee-side
          parse/usage error — see ``timed_out`` to distinguish).
        * ``raw_output``: Twee's full stdout; if no ``RESULT:`` line was
          found and Twee wrote to stderr (a parse/usage error), stderr is
          appended so the failure is diagnosable.
        * ``proof``: the parsed :class:`TweeProof` when ``status ==
          "Theorem"`` (call ``.to_dict()`` for a JSON-compatible form — kept
          as the live dataclass here, not pre-serialised, because
          :func:`atp.twee_check.check_twee_proof` consumes it directly),
          else ``None``.
        * ``timed_out``: ``True`` iff this function's own ``timeout`` (not
          one of Twee's ``--max-*`` budgets) killed the subprocess.

        Every function/constant name in ``raw_output`` and in ``proof``'s
        terms has already been translated back from whatever ASCII-safe
        token :func:`atp._tptp_problem.generate_tptp_problem_with_mapping`
        may have substituted (a non-ASCII or digit-leading kit-level name)
        to the ORIGINAL kit-level name (see
        :func:`reverse_map_twee_proof`); Twee's own axiom/lemma/goal
        numbering and the ``premise_<i>`` axiom names are untouched (they
        were never symbol names to begin with). A name the problem uses at
        two arities is a problem for Twee alone (it types a symbol by its name):
        it is written as one name per arity (see the module docstring) and
        handed back under the caller's name in both.
    """
    for i, premise in enumerate(premises, start=1):
        _require_equational(premise, f"premise {i}")
    _require_equational(conclusion, "conclusion")

    problem, name_map, restore = _twee_problem(list(premises), conclusion)
    stdout, stderr, timed_out = _spawn_twee(problem, timeout=timeout, use_wsl=use_wsl,
                                            twee_cmd=twee_cmd)

    if timed_out:
        return {"status": "Unknown", "raw_output": "", "proof": None,
                "timed_out": True, "proof_parse_error": None}

    status = _extract_result_status(stdout) or "Unknown"
    raw_output = stdout
    if status == "Unknown" and stderr:
        raw_output = f"{stdout}\n{stderr}" if stdout else stderr
    pred_rev, term_rev = name_map.reverse_rendered()
    # The names minted for a name used at two arities come first: the writer's own table
    # maps each of them to itself, and the first table to know a token decides.
    raw_output = reverse_map_text(raw_output, restore, pred_rev, term_rev)

    proof = None
    proof_parse_error = None
    if status == "Theorem":
        try:
            proof = reverse_map_twee_proof(parse_twee_proof(stdout), name_map)
            proof = _map_proof_terms(proof, lambda term: _restore_term_names(term, restore))
        except ValueError as exc:
            # A Theorem status with proof text outside this module's
            # distilled grammar (another Twee version, a reformat) must not
            # CRASH the caller: the status stands, the proof is honestly
            # absent, and the parser's complaint travels along so
            # TweeBackend can refuse PROVED with the reason on record
            # (review-confirmed: this previously raised out of decide()).
            proof_parse_error = str(exc)
    return {"status": status, "raw_output": raw_output, "proof": proof,
            "timed_out": False, "proof_parse_error": proof_parse_error}
