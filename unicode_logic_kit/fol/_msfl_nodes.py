"""MSFL node classes (sorted quantifiers/constants, Łukasiewicz operators) and to_fol reduction."""

import contextvars
import logging
from dataclasses import dataclass, fields, is_dataclass, replace
from typing import List, Optional, Tuple, TYPE_CHECKING

from ._fol_nodes import (
    Node, Z3Env, Variable, Constant, Number, Function,
    Atom, Not, And, Or, Xor, Implies, Iff, Quantifier,
    Count, Cardinality, Contrast, _COUNT_OPS, _COUNT_TOKEN_TO_OP, _count_bound,
    NODE_CLASSES, OPERATORS, register_operator,
    register_parser_op, _fold_binary, _normalise_quantifier_type, _number_text, _prover9_outermost,
    _QuotedConstant,
)
from ._identifiers import (
    constant_text, fresh_like, fresh_variable_like, fresh_variables, is_bare_constant,
    symbol_names,
)
from .naming import ParsingError
from ._team_nodes import SlashedExists
# PredicateTerm is a term-level leaf like Variable/Constant, so the shared
# renderers and the lambda-scope resolver here have to know it by name.
# Safe to import at module scope: _ho_nodes reaches only _fol_nodes and
# _so_nodes at import time, and takes its own Lambda dependency lazily.
from ._ho_nodes import PredicateTerm

if TYPE_CHECKING:
    # Type-hint only: a real (runtime) import here would be circular
    # (signature.py imports from .nodes, which re-exports the classes this
    # module defines) — see subsort_axioms's own docstring for why a Signature
    # is instead duck-typed at runtime (only its .subsorts mapping is read).
    from .signature import Signature

_logger = logging.getLogger(__name__)

# Why the Łukasiewicz nodes REFUSE the classical exports below: their to_msfol
# collapse (min/max/t-norm -> And/Or/...) changes the LOGIC, not just the syntax
# — fuzzy weak-disjunction excluded middle P ∨ ¬P is not Łukasiewicz-valid but
# its classical image is, so a silent collapse inside is_valid /
# is_valid_resolution returned wrong verdicts. The collapse stays available, but
# only explicitly: to_fol(node) first.
_LUK_NO_CLASSICAL_EXPORT = (
    "Łukasiewicz connectives are not classical — a silent classical collapse "
    "would decide the WRONG logic (fuzzy P ∨ ¬P is not Łukasiewicz-valid, its "
    "classical image is). Evaluate with semantics.fuzzy.evaluate or decide with "
    "atp.z3_fuzzy.fuzzy_is_valid / fuzzy_is_satisfiable; if the classical "
    "skeleton is really wanted, collapse explicitly with to_fol(node) first."
)

# What the relativisation of a fuzzy node adds to its refusal: relativisation is a
# step of the two-valued routes (sorts as guards), and a fuzzy formula that reaches
# it was given to one of them.
_LUK_NO_TWO_VALUED_ROUTE = (
    " A Łukasiewicz connective reached a two-valued route, which has no reading of "
    "it. Evaluate the formula with semantics.fuzzy.evaluate (a modal one with "
    "semantics.fuzzy_kripke.satisfies_fuzzy_modal), decide it with atp.z3_fuzzy, "
    "or collapse it explicitly with to_fol(node) if the classical skeleton is "
    "really wanted."
)


# =========================
# MSFL Nodes
# =========================

@dataclass(frozen=True)
class SortedQuantifier(Node):
    """A sort-restricted quantifier binding a variable to a named sort.

    type is "∀" (universal) or "∃" (existential); "forall" and "exists" are stored as
    the glyph, and any other type is a ValueError, as in Quantifier.
    Semantics: ∀x:S φ asserts φ holds for all elements of sort S;
    ∃x:S φ asserts φ holds for some element of sort S.
    Reduction to plain FOL is a later step.
    """

    _BINDS = ("individual", "variable", "formula")

    type: str
    variable: Variable
    sort: str
    formula: Node

    def __post_init__(self):
        """Store the one spelling of the quantifier type; refuse an unknown one."""
        _normalise_quantifier_type(self)

    def _tree_parts(self):
        return f"{self.type} {self.variable.name}:{self.sort}", [self.formula]

    def to_dict(self):
        return {
            "_type": "SortedQuantifier",
            "type": self.type,
            "variable": self.variable.to_dict(),
            "sort": self.sort,
            "formula": self.formula.to_dict(),
        }

    @staticmethod
    def from_dict(d):
        return SortedQuantifier(
            d["type"],
            Node.from_dict(d["variable"]),
            d["sort"],
            Node.from_dict(d["formula"]),
        )

    def to_msfol(self) -> "Node":
        return SortedQuantifier(self.type, self.variable, self.sort, self.formula.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        body = self.formula._relativize(facts)
        sort_atom = Atom(self.sort, (self.variable,))
        if self.type == "∀":
            return Quantifier("∀", self.variable, Implies(sort_atom, body))
        return Quantifier("∃", self.variable, And(sort_atom, body))

    def to_z3(self, env: Optional[Z3Env] = None):
        _logger.info("Auto-reducing %s to FOL for Z3 export.", type(self).__name__)
        return to_fol(self).to_z3(env)

    @_prover9_outermost
    def to_prover9(self) -> str:
        _logger.info("Auto-reducing %s to FOL for Prover9 export.", type(self).__name__)
        return to_fol(self).to_prover9()

    def to_tptp(self) -> str:
        _logger.info("Auto-reducing %s to FOL for TPTP export.", type(self).__name__)
        return to_fol(self).to_tptp()


@dataclass(frozen=True)
class SortedConstant(Node):
    """A constant symbol annotated with a sort name, e.g. alice:Human.

    Semantics: a ground term that belongs to the named sort.
    Reduction to plain FOL is a later step.
    """

    _IS_TERM = True
    _NAMES = ("constant", "name")

    name: str
    sort: str

    def _tree_parts(self):
        return f"{self.name}:{self.sort}", []

    def to_dict(self):
        return {"_type": "SortedConstant", "name": self.name, "sort": self.sort}

    @staticmethod
    def from_dict(d):
        return SortedConstant(d["name"], d["sort"])

    def to_msfol(self) -> "Node":
        return SortedConstant(self.name, self.sort)

    def _relativize(self, facts: list) -> "Node":
        facts.append(Atom(self.sort, (Constant(self.name),)))
        return Constant(self.name)

    def to_z3(self, env: Optional[Z3Env] = None):
        _logger.info("Auto-reducing %s to FOL for Z3 export.", type(self).__name__)
        return to_fol(self).to_z3(env)

    def to_prover9(self) -> str:
        _logger.info("Auto-reducing %s to FOL for Prover9 export.", type(self).__name__)
        return to_fol(self).to_prover9()

    def to_tptp(self) -> str:
        _logger.info("Auto-reducing %s to FOL for TPTP export.", type(self).__name__)
        return to_fol(self).to_tptp()

    def _tptp_symbol(self):
        """The constant word this node writes: it renders as the plain ``Constant`` of the same name."""
        return Constant(self.name)._tptp_symbol()


class _QuotedSortedConstant(SortedConstant):
    """A sorted constant the text wrote in quotes (``'foo':Human``), between the parse and the
    scope pass: the sorted counterpart of ``_QuotedConstant``."""


@dataclass(frozen=True)
class SortedCount(Node):
    """A sort-restricted counting quantifier ∃≥n / ∃≤n / ∃=n x:S over one sorted variable.

    The many-sorted counterpart of :class:`Count`: ``∃≥n x:S φ`` is true iff at least
    ``n`` DISTINCT elements OF SORT ``S`` satisfy ``φ`` (``∃≤n`` at most, ``∃=n`` exactly).
    ``op`` is ``"ge"`` / ``"le"`` / ``"eq"``; ``n`` is a non-negative-integer :class:`Number`
    kept SYMBOLIC (never expanded); ``variable`` is the bound counting variable; ``sort`` the
    sort name it ranges over; ``formula`` its matrix. Reduction to plain FOL relativises the
    matrix with the sort guard and reuses the distinct-witnesses encoding of :class:`Count`
    (see :meth:`_relativize`); :meth:`to_z3` / :meth:`to_prover9` / :meth:`to_tptp` auto-reduce.
    """

    _BINDS = ("individual", "variable", "formula")

    op: str
    n: Number
    variable: Variable
    sort: str
    formula: Node

    def __post_init__(self):
        """Validate the op code and that n is a non-negative integer Number."""
        if self.op not in _COUNT_OPS:
            raise ValueError(
                f"SortedCount: unknown op {self.op!r}; expected one of 'ge', 'le', 'eq'.")
        if not (isinstance(self.n, Number) and isinstance(self.n.value, int)
                and self.n.value >= 0):
            raise ValueError(
                "SortedCount: n must be a Number wrapping a non-negative integer.")

    def _tree_parts(self):
        """Return the ∃≥n x:S label (with the sorted bound variable) and the matrix."""
        return (f"{_COUNT_OPS[self.op]}{self.n.value} {self.variable.name}:{self.sort}",
                [self.formula])

    def to_dict(self):
        """Serialise to dict with op, n, sorted bound variable, and serialised matrix."""
        return {"_type": "SortedCount", "op": self.op, "n": self.n.to_dict(),
                "variable": self.variable.to_dict(), "sort": self.sort,
                "formula": self.formula.to_dict()}

    @staticmethod
    def from_dict(d):
        """Deserialise a SortedCount from a dict produced by to_dict."""
        return SortedCount(d["op"], Node.from_dict(d["n"]),
                           Node.from_dict(d["variable"]), d["sort"],
                           Node.from_dict(d["formula"]))

    def to_msfol(self) -> "Node":
        """Reduce the matrix to classical FOL; keep the sorted counting binder."""
        return SortedCount(self.op, self.n, self.variable, self.sort,
                           self.formula.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        """Guard the matrix with the sort predicate, then delegate to unsorted Count.

        ``∃≥n x:S φ`` ≡ '≥ n distinct x with (S(x) ∧ φ)'. Guarding the matrix and reusing
        :class:`Count`'s encoding is correct for EVERY op, because Count's ≤/= readings are
        themselves defined via 'at least' over the (now sort-guarded) matrix.
        """
        guarded = And(Atom(self.sort, (self.variable,)), self.formula._relativize(facts))
        return Count(self.op, self.n, self.variable, guarded)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Auto-reduce to FOL (sort-guarded Count), then translate to Z3."""
        _logger.info("Auto-reducing %s to FOL for Z3 export.", type(self).__name__)
        return to_fol(self).to_z3(env)

    @_prover9_outermost
    def to_prover9(self) -> str:
        """Auto-reduce to FOL (sort-guarded Count), then render Prover9 syntax."""
        _logger.info("Auto-reducing %s to FOL for Prover9 export.", type(self).__name__)
        return to_fol(self).to_prover9()

    def to_tptp(self) -> str:
        """Auto-reduce to FOL (sort-guarded Count), then render TPTP syntax."""
        _logger.info("Auto-reducing %s to FOL for TPTP export.", type(self).__name__)
        return to_fol(self).to_tptp()


# Shared rejection message: a sorted set-cardinality term is not first-order definable.
_NO_SORTED_CARDINALITY_EXPORT = (
    "SortedCardinality terms (|{v:S : φ}|) denote set cardinality, a second-order notion "
    "with no first-order counterpart. Keep the term at the AST level, or express a "
    "fixed-bound sorted count with the SortedCount quantifier (∃≥n / ∃≤n / ∃=n x:S)."
)


@dataclass(frozen=True)
class SortedCardinality(Node):
    """A sort-restricted set-cardinality term ``|{v:S : φ}|``: how many
    elements of sort ``S`` satisfy ``φ``.

    The many-sorted counterpart of :class:`Cardinality`. It BINDS ``variable`` (of sort
    ``sort``) over the matrix ``formula``. Set cardinality is genuinely second-order, so it
    has no first-order export: :meth:`to_z3` / :meth:`to_prover9` / :meth:`to_tptp` reject.
    """

    _IS_TERM = True
    _BINDS = ("individual", "variable", "formula")

    variable: Variable
    sort: str
    formula: Node

    def _tree_parts(self):
        """Return the |v:S| cardinality label (with the sorted bound variable) and the matrix."""
        return f"|{self.variable.name}:{self.sort}|", [self.formula]

    def to_dict(self):
        """Serialise to dict with the sorted bound variable and serialised matrix."""
        return {"_type": "SortedCardinality", "variable": self.variable.to_dict(),
                "sort": self.sort, "formula": self.formula.to_dict()}

    @staticmethod
    def from_dict(d):
        """Deserialise a SortedCardinality from a dict produced by to_dict."""
        return SortedCardinality(Node.from_dict(d["variable"]), d["sort"],
                                 Node.from_dict(d["formula"]))

    def to_msfol(self) -> "Node":
        """Reduce the matrix to classical FOL; keep the sorted cardinality binder."""
        return SortedCardinality(self.variable, self.sort, self.formula.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        """Guard the matrix with the sort predicate and fall back to unsorted Cardinality.

        ``|{v:S : φ}|`` = ``|{v : S(v) ∧ φ}|``. The result is still export-free (Cardinality
        rejects), but the reduction keeps the term semantically faithful under to_fol.
        """
        guarded = And(Atom(self.sort, (self.variable,)), self.formula._relativize(facts))
        return Cardinality(self.variable, guarded)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Reject Z3 export: sorted set cardinality has no first-order counterpart."""
        raise NotImplementedError(_NO_SORTED_CARDINALITY_EXPORT)

    def to_prover9(self) -> str:
        """Reject Prover9 export: sorted set cardinality has no first-order counterpart."""
        raise NotImplementedError(_NO_SORTED_CARDINALITY_EXPORT)

    def to_tptp(self) -> str:
        """Reject TPTP export: sorted set cardinality has no first-order counterpart."""
        raise NotImplementedError(_NO_SORTED_CARDINALITY_EXPORT)


@dataclass(frozen=True)
class WeakConjunction(Node):
    """Łukasiewicz weak conjunction (fuzzy min): min{x, y}.

    Uses the same glyph ∧ as classical And; distinct by class identity.
    """

    left: Node
    right: Node

    def _tree_parts(self):
        return "∧", [self.left, self.right]

    def to_dict(self):
        return {"_type": "WeakConjunction", "left": self.left.to_dict(), "right": self.right.to_dict()}

    @staticmethod
    def from_dict(d):
        return WeakConjunction(Node.from_dict(d["left"]), Node.from_dict(d["right"]))

    def to_msfol(self) -> "Node":
        return And(self.left.to_msfol(), self.right.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        raise RuntimeError("WeakConjunction._relativize called; call to_msfol() before _relativize." + _LUK_NO_TWO_VALUED_ROUTE)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Reject Z3 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_z3: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_prover9(self) -> str:
        """Reject Prover9 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_prover9: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_tptp(self) -> str:
        """Reject TPTP export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_tptp: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)


@dataclass(frozen=True)
class WeakDisjunction(Node):
    """Łukasiewicz weak disjunction (fuzzy max): max{x, y}.

    Uses the same glyph ∨ as classical Or; distinct by class identity.
    """

    left: Node
    right: Node

    def _tree_parts(self):
        return "∨", [self.left, self.right]

    def to_dict(self):
        return {"_type": "WeakDisjunction", "left": self.left.to_dict(), "right": self.right.to_dict()}

    @staticmethod
    def from_dict(d):
        return WeakDisjunction(Node.from_dict(d["left"]), Node.from_dict(d["right"]))

    def to_msfol(self) -> "Node":
        return Or(self.left.to_msfol(), self.right.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        raise RuntimeError("WeakDisjunction._relativize called; call to_msfol() before _relativize." + _LUK_NO_TWO_VALUED_ROUTE)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Reject Z3 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_z3: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_prover9(self) -> str:
        """Reject Prover9 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_prover9: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_tptp(self) -> str:
        """Reject TPTP export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_tptp: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)


@dataclass(frozen=True)
class StrongConjunction(Node):
    """Łukasiewicz strong conjunction (t-norm): max{0, x+y−1}."""

    left: Node
    right: Node

    def _tree_parts(self):
        return "⊗", [self.left, self.right]

    def to_dict(self):
        return {"_type": "StrongConjunction", "left": self.left.to_dict(), "right": self.right.to_dict()}

    @staticmethod
    def from_dict(d):
        return StrongConjunction(Node.from_dict(d["left"]), Node.from_dict(d["right"]))

    def to_msfol(self) -> "Node":
        return And(self.left.to_msfol(), self.right.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        raise RuntimeError("StrongConjunction._relativize called; call to_msfol() before _relativize." + _LUK_NO_TWO_VALUED_ROUTE)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Reject Z3 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_z3: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_prover9(self) -> str:
        """Reject Prover9 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_prover9: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_tptp(self) -> str:
        """Reject TPTP export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_tptp: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)


@dataclass(frozen=True)
class StrongDisjunction(Node):
    """Łukasiewicz strong disjunction (t-conorm): min{1, x+y}."""

    left: Node
    right: Node

    def _tree_parts(self):
        return "⊕", [self.left, self.right]

    def to_dict(self):
        return {"_type": "StrongDisjunction", "left": self.left.to_dict(), "right": self.right.to_dict()}

    @staticmethod
    def from_dict(d):
        return StrongDisjunction(Node.from_dict(d["left"]), Node.from_dict(d["right"]))

    def to_msfol(self) -> "Node":
        return Or(self.left.to_msfol(), self.right.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        raise RuntimeError("StrongDisjunction._relativize called; call to_msfol() before _relativize." + _LUK_NO_TWO_VALUED_ROUTE)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Reject Z3 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_z3: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_prover9(self) -> str:
        """Reject Prover9 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_prover9: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_tptp(self) -> str:
        """Reject TPTP export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_tptp: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)


@dataclass(frozen=True)
class LukNegation(Node):
    """Łukasiewicz negation: 1−x.

    Uses the same glyph ¬ as classical Not; distinct by class identity.
    """

    formula: Node

    def _tree_parts(self):
        return "¬", [self.formula]

    def to_dict(self):
        return {"_type": "LukNegation", "formula": self.formula.to_dict()}

    @staticmethod
    def from_dict(d):
        return LukNegation(Node.from_dict(d["formula"]))

    def to_msfol(self) -> "Node":
        return Not(self.formula.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        raise RuntimeError("LukNegation._relativize called; call to_msfol() before _relativize." + _LUK_NO_TWO_VALUED_ROUTE)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Reject Z3 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_z3: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_prover9(self) -> str:
        """Reject Prover9 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_prover9: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_tptp(self) -> str:
        """Reject TPTP export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_tptp: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)


@dataclass(frozen=True)
class LukImplication(Node):
    """Łukasiewicz implication: min{1, 1−x+y}.

    Uses the same glyph → as classical Implies; distinct by class identity.
    """

    left: Node
    right: Node

    def _tree_parts(self):
        return "→", [self.left, self.right]

    def to_dict(self):
        return {"_type": "LukImplication", "left": self.left.to_dict(), "right": self.right.to_dict()}

    @staticmethod
    def from_dict(d):
        return LukImplication(Node.from_dict(d["left"]), Node.from_dict(d["right"]))

    def to_msfol(self) -> "Node":
        return Implies(self.left.to_msfol(), self.right.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        raise RuntimeError("LukImplication._relativize called; call to_msfol() before _relativize." + _LUK_NO_TWO_VALUED_ROUTE)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Reject Z3 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_z3: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_prover9(self) -> str:
        """Reject Prover9 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_prover9: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_tptp(self) -> str:
        """Reject TPTP export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_tptp: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)


@dataclass(frozen=True)
class LukEquivalence(Node):
    """Łukasiewicz equivalence: 1−|x−y|.

    Uses the same glyph ↔ as classical Iff; distinct by class identity.
    """

    left: Node
    right: Node

    def _tree_parts(self):
        return "↔", [self.left, self.right]

    def to_dict(self):
        return {"_type": "LukEquivalence", "left": self.left.to_dict(), "right": self.right.to_dict()}

    @staticmethod
    def from_dict(d):
        return LukEquivalence(Node.from_dict(d["left"]), Node.from_dict(d["right"]))

    def to_msfol(self) -> "Node":
        return Iff(self.left.to_msfol(), self.right.to_msfol())

    def _relativize(self, facts: list) -> "Node":
        raise RuntimeError("LukEquivalence._relativize called; call to_msfol() before _relativize." + _LUK_NO_TWO_VALUED_ROUTE)

    def to_z3(self, env: Optional[Z3Env] = None):
        """Reject Z3 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_z3: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_prover9(self) -> str:
        """Reject Prover9 export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_prover9: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)

    def to_tptp(self) -> str:
        """Reject TPTP export: the classical collapse must be explicit (to_fol first)."""
        raise NotImplementedError(f"to_tptp: {type(self).__name__} — " + _LUK_NO_CLASSICAL_EXPORT)


# =========================
# Operator registration
# =========================
#
# Self-register the Łukasiewicz operators with the central renderers. Each uses
# the same glyph/markup as its classical counterpart but is distinct by class
# identity (e.g. LukNegation renders ¬ like Not but lowers differently).

register_operator(LukNegation, "prefix", "¬", "\\lnot ", 4)
register_operator(WeakConjunction, "level2", "∧", "\\land", 3)
register_operator(WeakDisjunction, "level2", "∨", "\\lor", 3)
register_operator(StrongConjunction, "level2", "⊗", "\\otimes", 3)
register_operator(StrongDisjunction, "level2", "⊕", "\\oplus", 3)
register_operator(LukImplication, "binary_implies", "→", "\\rightarrow", 2)
register_operator(LukEquivalence, "binary_iff", "↔", "\\leftrightarrow", 1)


# =========================
# Parser registration (MSFL / FL Łukasiewicz + sorted quantifier/constant)
# =========================
#
# The Łukasiewicz connectives appear in both MSFL (sorted) and FL (unsorted)
# modes with identical grammar fragments; they register once per mode. The
# transforms mirror LukConnectivesMixin exactly. The sorted quantifier registers
# for MSFOL and MSFL (both sorted), the unsorted Łukasiewicz quantifier for FL,
# and sorted-constant handling rides on the SORTED term-layer flag (selected by
# build_grammar for msfol/msfl) plus the sorted_const_ transform here.


def _sorted_quantifier_transform(items):
    """Build a SortedQuantifier from [FORALL/EXISTS, Variable, SORT, body]."""
    quant_tok, var, sort_tok, formula = items
    sort = str(sort_tok)[1:]  # strip leading ':'
    return SortedQuantifier(str(quant_tok), var, sort, formula)


def _sorted_const_transform(items):
    """Build a SortedConstant from [NAME/CONSTANT/QUOTED_NAME, SORT].

    NAME and QUOTED_NAME are converted to a Constant by their token handlers (the
    quoted one with its escapes undone), CONSTANT arrives as a raw token; either way
    the name is the constant's own.
    """
    first, sort_tok = items
    name = first.name if isinstance(first, Constant) else str(first)
    sort = str(sort_tok)[1:]  # strip leading ':'
    kind = _QuotedSortedConstant if isinstance(first, _QuotedConstant) else SortedConstant
    return kind(name, sort)


def _luk_quantifier_transform(items):
    """Build an unsorted Quantifier (FL mode) from [FORALL/EXISTS, Variable, body]."""
    return Quantifier(str(items[0]), items[1], items[2])


# --- prefix: ¬ (LukNegation) in MSFL and FL ---
for _m in ("msfl", "fl"):
    register_parser_op(LukNegation, _m, "prefix", "luk_not_", '"¬" prefix',
                       lambda items: LukNegation(items[0]))

# --- level2: ∧ ∨ ⊗ ⊕ (weak/strong) in MSFL and FL ---
for _m in ("msfl", "fl"):
    register_parser_op(WeakConjunction, _m, "level2", "weak_and_", '"∧"',
                       lambda items: _fold_binary(items, WeakConjunction),
                       only_name="only_weak_and")
    register_parser_op(WeakDisjunction, _m, "level2", "weak_or_", '"∨"',
                       lambda items: _fold_binary(items, WeakDisjunction),
                       only_name="only_weak_or")
    register_parser_op(StrongConjunction, _m, "level2", "strong_and_", '"⊗"',
                       lambda items: _fold_binary(items, StrongConjunction),
                       only_name="only_strong_and")
    register_parser_op(StrongDisjunction, _m, "level2", "strong_or_", '"⊕"',
                       lambda items: _fold_binary(items, StrongDisjunction),
                       only_name="only_strong_or")

# --- implication: → (LukImplication) in MSFL and FL ---
# Binary levels store just the glyph; build_grammar assembles the right-assoc rule.
for _m in ("msfl", "fl"):
    register_parser_op(LukImplication, _m, "implication", "luk_implies_", '"→"',
                       lambda items: LukImplication(items[0], items[1]))

# --- biimplication: ↔ (LukEquivalence) in MSFL and FL ---
for _m in ("msfl", "fl"):
    register_parser_op(LukEquivalence, _m, "biimplication", "luk_iff_", '"↔"',
                       lambda items: LukEquivalence(items[0], items[1]))

# --- quantifier: sorted ∀x:S / ∃x:S (MSFOL, MSFL); unsorted (FL) ---
register_parser_op(SortedQuantifier, "msfol", "quantifier", "sorted_quantifier_",
                   "(FORALL | EXISTS) VARIABLE SORT prefix", _sorted_quantifier_transform)
register_parser_op(SortedQuantifier, "msfl", "quantifier", "sorted_quantifier_",
                   "(FORALL | EXISTS) VARIABLE SORT prefix", _sorted_quantifier_transform)
register_parser_op(Quantifier, "fl", "quantifier", "quantifier_",
                   "(FORALL | EXISTS) VARIABLE prefix", _luk_quantifier_transform)

# --- sorted constant transform (term layer, MSFOL + MSFL via the SORTED flag) ---
# build_grammar emits the NAME SORT / CONSTANT SORT / QUOTED_NAME SORT ->
# sorted_const_ rules for
# sorted modes; the transform is registered as a non-grammar-contributing handler
# so it is attached to the assembled Transformer for those modes.
for _m in ("msfol", "msfl"):
    register_parser_op(SortedConstant, _m, "quantifier", "sorted_const_",
                       "", _sorted_const_transform)


def _sorted_count_transform(items):
    """Build a SortedCount from [COUNTOP glyph, NUMBER, Variable, SORT, body]."""
    op = _COUNT_TOKEN_TO_OP[str(items[0])]
    n = _count_bound(items[0], items[1])   # a CountBoundError (ParsingError) if not a count
    sort = str(items[3])[1:]  # strip leading ':'
    return SortedCount(op, Number(n), items[2], sort, items[4])


def _sorted_cardinality_transform(items):
    """Build a SortedCardinality from [VARIABLE, SORT, formula]."""
    var, sort_tok, formula = items
    return SortedCardinality(var, str(sort_tok)[1:], formula)  # strip leading ':'


# --- sorted counting quantifier: ∃≥n / ∃≤n / ∃=n x:S (SortedCount), MSFOL only ---
# The classical unsorted Count lives in fol/modal/second-order; MSFOL, where every
# binder is sorted, gets the sort-annotated counting quantifier instead. COUNTOP is
# the shared priority-5 terminal (∃ followed by ≥/≤/=).
register_parser_op(SortedCount, "msfol", "quantifier", "sorted_count_",
                   "COUNTOP NUMBER VARIABLE SORT prefix", _sorted_count_transform,
                   terminal_name="COUNTOP", terminal_def="COUNTOP.5: /∃[≥≤=]/")

# --- sorted set-cardinality term: |{v:S : φ}| (SortedCardinality), MSFOL only ---
# Handler-only op: the grammar alternative is emitted by the SORTED term-extra in
# build_grammar (like sorted_const_); the transform is attached to the Transformer.
register_parser_op(SortedCardinality, "msfol", "quantifier", "sorted_cardinality_",
                   "", _sorted_cardinality_transform)


# =========================
# Lambda-Calculus Nodes
# =========================

@dataclass(frozen=True)
class LambdaVar(Node):
    """A lambda-bound variable, distinct from logical Variable.

    Kept separate so lambda binding and logical binding never get confused.
    """

    _IS_TERM = True
    _NAMES = ("lambda", "name")

    name: str

    def _tree_parts(self):
        return f"LambdaVar: {self.name}", []

    def to_dict(self):
        return {"_type": "LambdaVar", "name": self.name}

    @staticmethod
    def from_dict(d):
        return LambdaVar(d["name"])

    def to_msfol(self) -> "Node":
        raise NotImplementedError("Beta-reduce lambda terms before the MSFL export pipeline.")

    def _relativize(self, facts: list) -> "Node":
        raise NotImplementedError("Beta-reduce lambda terms before the MSFL export pipeline.")

    def to_z3(self, env: Optional[Z3Env] = None):
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")

    def to_prover9(self) -> str:
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")

    def to_tptp(self) -> str:
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")


@dataclass(frozen=True)
class Lambda(Node):
    """A lambda abstraction λparam. body.

    param is a LambdaVar object, mirroring how Quantifier holds a Variable object.
    """

    _BINDS = ("lambda", "param", "body")

    param: LambdaVar
    body: Node

    def _tree_parts(self):
        return f"λ {self.param.name}", [self.body]

    def to_dict(self):
        return {"_type": "Lambda", "param": self.param.to_dict(), "body": self.body.to_dict()}

    @staticmethod
    def from_dict(d):
        return Lambda(LambdaVar.from_dict(d["param"]), Node.from_dict(d["body"]))

    def to_msfol(self) -> "Node":
        raise NotImplementedError("Beta-reduce lambda terms before the MSFL export pipeline.")

    def _relativize(self, facts: list) -> "Node":
        raise NotImplementedError("Beta-reduce lambda terms before the MSFL export pipeline.")

    def to_z3(self, env: Optional[Z3Env] = None):
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")

    def to_prover9(self) -> str:
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")

    def to_tptp(self) -> str:
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")


@dataclass(frozen=True)
class Application(Node):
    """A lambda application func(arg)."""

    func: Node
    arg: Node

    def _tree_parts(self):
        return "App", [self.func, self.arg]

    def to_dict(self):
        return {"_type": "Application", "func": self.func.to_dict(), "arg": self.arg.to_dict()}

    @staticmethod
    def from_dict(d):
        return Application(Node.from_dict(d["func"]), Node.from_dict(d["arg"]))

    def to_msfol(self) -> "Node":
        raise NotImplementedError("Beta-reduce lambda terms before the MSFL export pipeline.")

    def _relativize(self, facts: list) -> "Node":
        raise NotImplementedError("Beta-reduce lambda terms before the MSFL export pipeline.")

    def to_z3(self, env: Optional[Z3Env] = None):
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")

    def to_prover9(self) -> str:
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")

    def to_tptp(self) -> str:
        raise NotImplementedError("Lambda terms must be beta-reduced and lambda-eliminated before export.")


# =========================
# Free-variable computation
# =========================

def free_variables(node: Node) -> set:
    """Return the set of free Variable and LambdaVar occurrences in node.

    The returned set is mixed: it may contain Variable objects (bound by the
    quantifiers, the counting quantifiers and the cardinality terms) and LambdaVar
    objects (bound by Lambda).
    The two kinds are kept distinct so that a lambda binder over LambdaVar("x")
    never accidentally removes a logical Variable("x") from the free set.
    """
    if isinstance(node, (Variable, LambdaVar)):
        return {node}
    if isinstance(node, (Constant, Number, SortedConstant)):
        return set()
    if isinstance(node, SlashedExists):
        # The slash set is not decoration: each name is a free OCCURRENCE of the
        # variable it references (the team column the witness must be independent
        # of), so it belongs in the free set alongside the matrix's variables. A
        # slash name is free unless the SlashedExists' own binder captures it (it
        # cannot — a variable never independent of itself is meaningless, but the
        # subtraction below keeps the rule uniform). Omitting them would let the
        # capture-avoidance machinery (canonicalize / _subst) mint a fresh name
        # equal to a free slash name and silently capture it.
        slashed = {Variable(n) for n in node.slashed}
        return (free_variables(node.formula) | slashed) - {node.variable}
    if not is_dataclass(node):
        raise TypeError(f"free_variables: unknown node type {type(node).__name__}")
    binding = node._binding()
    if binding is not None and binding.kind in ("individual", "lambda"):
        # The bound name is a Variable or a LambdaVar node. (A predicate quantifier
        # and ↓ bind names that are no variables, so they take none away here.)
        return free_variables(getattr(node, binding.scope_field)) - {getattr(node, node._BINDS[1])}
    # Structural: for any non-binder, non-leaf node the free variables are the
    # union of its children's. Covers Atom, Function, Application, Not, and every
    # binary connective uniformly — and any future structural node type.
    result: set = set()
    for child in node._child_nodes():
        result |= free_variables(child)
    return result


# =========================
# Capture-avoiding beta-reduction
# =========================

BETA_REDUCTION_LIMIT = 10_000


class ReductionLimitError(Exception):
    """Raised when a lambda reduction exceeds its limit.

    ``beta_reduce`` raises it after ``BETA_REDUCTION_LIMIT`` (10 000) steps, and
    ``beta_eta_normalize`` after ``BETA_ETA_ROUND_LIMIT`` (100) alternation
    rounds — both signalling a term that is (likely) not strongly normalizing.
    """
    pass


def _names_in(node: Node) -> set:
    """Return all Variable and LambdaVar nodes appearing in node (free and bound)."""
    if isinstance(node, (Variable, LambdaVar)):
        return {node}
    if isinstance(node, (Constant, Number, SortedConstant)):
        return set()
    # Structural union over children. A binder's bound variable is itself a Node
    # child (Lambda.param, Quantifier.variable), so it is included here — exactly
    # what "names in, free and bound" requires.
    result: set = set()
    if isinstance(node, SlashedExists):
        # Slash names are variable references but plain strings, so _child_nodes()
        # misses them; add them so a fresh-name mint never collides with one.
        result |= {Variable(n) for n in node.slashed}
    for child in node._child_nodes():
        result |= _names_in(child)
    return result


def subst_slash_set(term: "SlashedExists", target: Node, replacement: Node) -> Node:
    """Rewrite a slashed existential's SLASH SET under ``target := replacement``.

    The slash set names variables (team columns) bound by ENCLOSING quantifiers, so a
    mention of ``target`` there is rewritten *before* the binder's own shadowing check
    — unlike the matrix, the annotation is not shadowed by ``term.variable``.
    Substituting a slash entry transforms the annotation by what replaces it:

    * another **Variable** ``z`` → rename the entry ``x ↦ z``; independence is now
      from column ``z``. The constraint is preserved, never dropped.
    * a **ground or compound term** → that column no longer exists, so "independent
      of ``x``" is vacuous and the entry is dropped. Since
      :class:`~unicode_logic_kit.fol._team_nodes.SlashedExists` requires a non-empty
      slash set, an emptied one degrades to a plain existential — so the return type
      is a general :class:`Node`, not necessarily a ``SlashedExists``.

    The matrix is left untouched; callers substitute into it themselves.
    """
    slashed = term.slashed
    if not (isinstance(target, Variable) and target.name in slashed):
        return term
    if isinstance(replacement, Variable):
        return replace(term, slashed=tuple(replacement.name if n == target.name else n
                                           for n in slashed))
    slashed = tuple(n for n in slashed if n != target.name)
    if not slashed:
        return Quantifier("∃", term.variable, term.formula)
    return replace(term, slashed=slashed)


def _fresh_name(base: str, avoid: set) -> str:
    """A fresh object-variable name for the binder ``base`` that is being alpha-renamed.

    ``avoid`` is a set of ``Variable`` / ``LambdaVar`` nodes and the result differs
    from the name of every one of them. It is also a name the kit's own parser
    reads back: one letter and digits (``y`` becomes ``y0``, then ``y1``, …).
    The earlier ``y_0`` was printed by ``to_unicode_str`` and rejected by every
    parser mode, because VARIABLE takes no underscore. Deterministic: the first
    free ``letter`` + N, N = 0, 1, …

    A name is only as safe as the set it is checked against: the caller passes
    the replacement's free variables AND every name inside the scope being
    renamed, bound ones included, or the renamed occurrences are captured by an
    inner binder that already used the new name.
    """
    return fresh_variable_like(base, {n.name for n in avoid})


def _binder_avoid(name: str, scope: Node, target: Node, replacement: Node,
                  slashed: Tuple[str, ...] = ()) -> frozenset:
    """Every name a binder that is renamed during ``scope[target := replacement]`` must avoid.

    ``name`` is the bound name being replaced and ``scope`` what it is bound in. The new
    name is checked, as a string, against

    * every name the scope and the replacement carry, of every kind: a constant, a function,
      a predicate or a sort spelled like the new binder would print as the very same word,
      and a constant of the replacement that ends up inside the scope is one of them;
    * the TARGET: the renamed scope is substituted next, and a binder renamed onto the
      target's own spelling would have its occurrences replaced by the replacement (``∀x1 P(x1)``
      under ``x0 := x1`` would come out as ``∀x0 P(x1)``, with a free ``x1`` the input
      does not have);
    * the old name itself, and the slash names of a slashed existential, which refer to
      enclosing variables.

    The one place this set is built, so the generic substitution and the proof searches'
    substitution (:func:`unicode_logic_kit.atp.fitch._subst_var`) mint the same name: a checker
    that recomputes an instance compares it with the searched one structurally.
    """
    names = set(symbol_names(scope, replacement))
    names.update(slashed)
    names.add(name)
    target_name = getattr(target, "name", None)
    if target_name is not None:
        names.add(target_name)
    return frozenset(names)


def _fresh_binder_name(binder: Node, body: Node, target: Node, replacement: Node,
                       fv_repl: set, slashed: Tuple[str, ...] = ()) -> str:
    """A name for the renamed object variable ``binder`` (see :func:`_binder_avoid`).

    ``fv_repl``, the free variables of ``replacement``, are names the replacement carries and are
    avoided with them.
    """
    return fresh_variable_like(
        binder.name, _binder_avoid(binder.name, body, target, replacement, slashed)
        | {v.name for v in fv_repl})


def _fresh_bound_name(kind: str, name: str, avoid: frozenset) -> str:
    """A new name for a binder that binds ``name`` as a ``kind``, of the shape its position reads.

    An object variable is one letter and digits (``x`` becomes ``x0``). A lambda parameter and a
    nominal may be a variable or a longer name, and a parameter a predicate, so the new name keeps
    the shape of the old one: ``foo`` becomes ``foo_0``, ``P`` becomes ``P_0`` (see
    :func:`~unicode_logic_kit.fol._identifiers.fresh_like`). A bound predicate is upper-case
    whatever its old name was.
    """
    if kind == "individual":
        return fresh_variable_like(name, avoid)
    if kind == "predicate" and not name[:1].isupper():
        name = "P"
    return fresh_like(name, avoid)


def _agent_terms(node: Node) -> tuple:
    """The agent terms ``node`` itself carries: the subscript of ``K_a``, the group of ``E_{a,b}``."""
    agent = getattr(node, "agent", None)
    agents = getattr(node, "group", ()) if agent is None else (agent,)
    return tuple(a for a in agents if isinstance(a, Node))


def free_symbols(node: Node) -> frozenset:
    """The names that occur free in ``node``, of every kind, as ``(kind, name)`` pairs.

    The kinds are those of :class:`~unicode_logic_kit.fol.nodes.Node` (``"individual"``,
    ``"lambda"``, ``"predicate"``, ``"nominal"``, ``"function"``, ``"constant"``) and two for a name
    that a text can only write bare: ``"agent"`` for a constant in the subscript of an agent
    operator (``K_a`` has no quoted form) and ``"sort"``. A name in a slash set is an occurrence
    of the variable it names. :func:`free_variables` answers the narrower question which
    variables are free.
    """
    found = set()
    stack: list = [(node, frozenset())]
    while stack:
        current, bound = stack.pop()
        if current._NAMES is not None:
            kind, name_field = current._NAMES
            symbol = (kind, getattr(current, name_field))
            if symbol not in bound:
                found.add(symbol)
        if isinstance(getattr(current, "sort", None), str):
            found.add(("sort", current.sort))
        found.update(("agent", a.name) for a in _agent_terms(current) if isinstance(a, Constant))
        found.update({("individual", name) for name in getattr(current, "slashed", ())} - bound)
        binding = current._binding()
        if binding is None:
            stack.extend((child, bound) for child in current._child_nodes())
        else:
            stack.append((getattr(current, binding.scope_field),
                          bound | {(binding.kind, binding.name)}))
    return frozenset(found)


#: For each kind of binder, the kinds of free name that a formula put into its scope may not
#: carry under the bound name. The first is what the binder binds: ``∀x`` a variable, ``∀P`` a
#: predicate, ``↓i`` a nominal, ``λx`` a parameter. The others would be bound by the TEXT only,
#: which knows a name and not its kind: under ``λy.`` the text ``R(y, y)`` cannot say that its
#: first ``y`` is the free variable that was substituted in, ``K_a`` under ``∀a`` reads as the
#: bound agent, and the innermost binder of a name takes a parameter of that name from ``λ``. A
#: name of the sort ``S`` meets ``∀S`` because the sort and the predicate ``S`` are one symbol. A
#: constant in term position is not in the table: it is written in quotes where its bare name would
#: be read as something else.
_CAPTURED_KINDS = {
    "individual": ("individual", "lambda", "agent"),
    "predicate": ("predicate", "lambda", "sort"),
    "nominal": ("nominal", "lambda"),
    "lambda": ("lambda", "individual", "predicate", "function", "nominal", "agent"),
}


def _would_capture(node: Node, target: Node, replacement: Node, free: frozenset) -> bool:
    """Whether the binder ``node`` has to be renamed before ``replacement`` enters its scope.

    ``free`` is :func:`free_symbols` of the replacement, which may be of any kind
    (:data:`_CAPTURED_KINDS`). Two cases need more than the table. A constant that has a bare text
    meets a ``λ`` of its name: the text of the constant would be the parameter (the constant could
    be quoted instead, a renamed parameter reads better). And a constant ``a`` that replaces a
    variable is a plain constant by itself, but an unquotable ``K_a`` where the variable is an agent.
    """
    binding = node._binding()
    if any((kind, binding.name) in free for kind in _CAPTURED_KINDS[binding.kind]):
        return True
    if ("constant", binding.name) not in free:
        return False
    if binding.kind == "lambda" and is_bare_constant(binding.name):
        return True
    return (binding.kind in ("individual", "lambda") and isinstance(replacement, Constant)
            and any(target in _agent_terms(inner)
                    for inner in getattr(node, binding.scope_field).walk()))


def _with_bound_name(node: Node, new_name: str, scope: Node) -> Node:
    """The binder ``node`` binding ``new_name`` over ``scope`` instead; every other field is kept."""
    _, name_field, scope_field = node._BINDS
    bound = getattr(node, name_field)
    return replace(node, **{name_field: new_name if isinstance(bound, str) else type(bound)(new_name),
                            scope_field: scope})


def _rename_symbol(term: Node, symbol: Tuple[str, str], new_name: str) -> Node:
    """Give the free occurrences of ``symbol``, a ``(kind, name)`` pair, the name ``new_name``.

    Stops at a binder of the same kind and name. The caller guarantees that ``new_name`` does not
    occur anywhere in ``term``, so no capture check is needed here.
    """
    if term._NAMES is not None:
        kind, name_field = term._NAMES
        if (kind, getattr(term, name_field)) == symbol:
            term = replace(term, **{name_field: new_name})
    if isinstance(term, SlashedExists) and symbol[0] == "individual":
        # The slash set refers to ENCLOSING binders by name, so a mention of the
        # renamed variable is updated even when the matrix is shadowed.
        term = replace(term, slashed=tuple(new_name if n == symbol[1] else n for n in term.slashed))
    binding = term._binding()
    if binding is None:
        return term.map_children(lambda c: _rename_symbol(c, symbol, new_name))
    if (binding.kind, binding.name) == symbol:
        return term  # shadowed
    scope = _rename_symbol(getattr(term, binding.scope_field), symbol, new_name)
    return replace(term, **{binding.scope_field: scope})


def _rename(term: Node, old_var, new_var) -> Node:
    """Replace all free occurrences of ``old_var`` with ``new_var``, stopping at shadowing binders.

    The two are nodes of one class (``Variable``, ``LambdaVar`` or ``Nominal``). Caller guarantees
    new_var.name does not appear anywhere in term, so no capture check is needed here.
    """
    return _rename_symbol(term, (old_var._NAMES[0], old_var.name), new_var.name)


def _subst(term: Node, target: Node, replacement: Node, free: frozenset) -> Node:
    """Capture-avoiding substitution of target with replacement in term.

    ``free`` = ``free_symbols(replacement)``, precomputed by the caller.
    target is a LambdaVar (beta-reduction) or a Variable (grounding a quantified
    object variable); replacement may be any Node. Substitution stops at a binder that
    rebinds the target and alpha-renames any binder, of every kind, that would otherwise
    capture a free name of the replacement (:func:`_would_capture`).
    """
    if term == target:
        return replacement
    if isinstance(term, (Variable, LambdaVar, Constant, Number, SortedConstant)):
        return term
    if isinstance(term, SlashedExists):
        rewritten = subst_slash_set(term, target, replacement)
        if not isinstance(rewritten, SlashedExists):
            # The slash set was emptied and degraded to a plain ∃; substitute there.
            return _subst(rewritten, target, replacement, free)
        term = rewritten
    binding = term._binding()
    if binding is None:
        # Structural: Atom, Function, Application, Not, the binary connectives, the modal
        # operators. These are not binders, so just substitute into every child.
        return term.map_children(lambda c: _subst(c, target, replacement, free))
    if target._NAMES is not None and (binding.kind, binding.name) == (target._NAMES[0], target.name):
        return term  # target rebound here — substitution stops
    scope = getattr(term, binding.scope_field)
    if not _would_capture(term, target, replacement, free):
        return replace(term, **{binding.scope_field: _subst(scope, target, replacement, free)})
    # The new name avoids the target as well as the scope and the replacement: the renamed scope
    # is substituted next. The slash set of an IF-logic binder names variables too.
    fresh = _fresh_bound_name(binding.kind, binding.name, _binder_avoid(
        binding.name, scope, target, replacement, getattr(term, "slashed", ())))
    renamed = _rename_symbol(scope, (binding.kind, binding.name), fresh)
    return _with_bound_name(term, fresh, _subst(renamed, target, replacement, free))


#: Fields that hold a Node which is no formula, in a node that is a formula.
_NO_FORMULA_FIELDS = frozenset({"variable", "param", "agent", "group", "nominal", "n", "args",
                                "func", "arg", "body"})


def _name_worlds(node: Node) -> Node:
    """:func:`_name_world_children` for ``node`` and everything under it."""
    return _name_world_children(node).map_children(_name_worlds)


def _name_world_children(node: Node) -> Node:
    """Read a variable or constant that stands where a formula has to as the nominal of its name.

    ``λi. ◇i`` binds the nominal ``i``. Its argument is parsed as a term, because the text does not
    say which it is, so contracting ``(λi. ◇i)(j)`` puts the term ``j`` under ``◇``. A term has no
    truth value; the bare name in formula position is the nominal, as it is when it is parsed there.
    """
    from ._hybrid_nodes import Nominal
    if not node._IS_TERM:
        for field in fields(node):
            child = getattr(node, field.name)
            if field.name not in _NO_FORMULA_FIELDS and isinstance(child, (Variable, Constant)):
                node = replace(node, **{field.name: Nominal(child.name)})
    return node


def substitute(term: Node, target, replacement: Node) -> Node:
    """Substitute target with replacement in term, with full capture avoidance.

    ``target`` is a LambdaVar (beta-reduction) or a Variable (grounding a quantified
    object variable into a Constant). Returns a new Node; the input is never mutated.

    No free name of the replacement is bound by the result, whatever kind of name it is: a
    variable or parameter, a predicate under ``∀P`` / ``∃P``, a nominal under ``↓i``. The binder is
    renamed first. It is renamed too where only the TEXT of the result would bind the name: an agent
    ``K_a`` under ``∀a``, a predicate ``P`` under ``λP``.
    """
    result = _subst(term, target, replacement, free_symbols(replacement))
    if isinstance(target, LambdaVar) and isinstance(replacement, (Variable, Constant)):
        return _name_worlds(result)
    return result


def _weak_head(node: Node, steps: list) -> Node:
    """Contract the redex at the head of ``node`` until there is none: only the function part of an
    application is reduced, nothing under a ``λ`` and nothing in an argument."""
    # Iterative in the contractions, so that a divergent term (e.g. Omega) hits the step counter
    # before Python's recursion limit.
    while isinstance(node, Application):
        func = _weak_head(node.func, steps)
        if not isinstance(func, Lambda):
            return Application(func, node.arg)
        steps[0] += 1
        if steps[0] > BETA_REDUCTION_LIMIT:
            raise ReductionLimitError(
                f"beta-reduction exceeded {BETA_REDUCTION_LIMIT} steps; "
                "term may not be strongly normalizing."
            )
        node = substitute(func.body, func.param, node.arg)
    return node


def _beta_reduce(node: Node, steps: list) -> Node:
    # Normal order: a redex is contracted before anything inside its ``λ`` or its argument is
    # reduced. A redex in there may have no normal form and still not matter, because the
    # contraction drops it, so this order alone reaches the normal form of every term that has one.
    node = _weak_head(node, steps)
    if isinstance(node, (Variable, LambdaVar, Constant, Number, SortedConstant)):
        return node  # leaves
    # Structural (an Application without a redex at its head, Lambda, Quantifier,
    # SortedQuantifier, Atom, Function, Not, and the binary connectives): reduce inside
    # every child. Bound-variable fields are leaves, so they pass through unchanged.
    before = steps[0]
    reduced = node.map_children(lambda c: _beta_reduce(c, steps))
    # A child that was a redex may have become a bare name: ``□((λi. i)(j))`` is ``□j``.
    return reduced if steps[0] == before else _name_world_children(reduced)


def beta_reduce(node: Node) -> Node:
    """Reduce node to beta-normal form using normal-order strategy.

    The leftmost of the outermost redexes is contracted first, so a term that has a normal form
    reaches it, also where a part of it has none: ``(λf. f(Ω))(λz. Q)`` is ``Q``.

    Raises ReductionLimitError if more than BETA_REDUCTION_LIMIT steps are taken, or if the
    contractions nest the result deeper than the interpreter can recurse, which is how a term
    whose every contraction leaves another redex further inside ends (``(λx. ¬x(x))(λx. ¬x(x))``).
    Returns a new Node; the input is never mutated.
    """
    steps = [0]
    try:
        return _beta_reduce(node, steps)
    except RecursionError:
        if not steps[0]:
            raise           # nothing was contracted: the formula itself is nested that deep
        raise ReductionLimitError(
            f"beta-reduction nested the term deeper than the recursion limit after {steps[0]} "
            "steps; term may not be strongly normalizing.") from None


# =========================
# Eta-reduction
# =========================

def _eta_reduce(node: Node) -> Node:
    """Single bottom-up pass contracting all eta-redexes.

    At each Lambda node, after recursing the body, checks three conditions:
    1. body is an Application,
    2. body.arg is the bound parameter (same LambdaVar),
    3. the parameter is NOT free in body.func.
    When all hold, contracts λp. f(p) → f.  One pass suffices because
    contraction returns body.func, which was already recursed.
    """
    if isinstance(node, (Variable, LambdaVar, Constant, Number, SortedConstant)):
        return node
    if isinstance(node, Lambda):
        reduced_body = _eta_reduce(node.body)
        if (isinstance(reduced_body, Application)
                and reduced_body.arg == node.param
                and node.param not in free_variables(reduced_body.func)):
            return reduced_body.func  # eta-contract: λp. f(p) → f
        return Lambda(node.param, reduced_body)
    # Structural (Application, Quantifier, SortedQuantifier, Atom, Function, Not,
    # and the binary connectives): recurse into every child. A Quantifier is
    # never an eta-redex; it is only recursed into.
    return node.map_children(_eta_reduce)


def eta_reduce(node: Node) -> Node:
    """Reduce node to eta-normal form (λx. f(x) → f when x ∉ fv(f)).

    Contracts all eta-redexes bottom-up in a single structural pass.
    Quantifiers are NOT treated as eta-redexes; they are only recursed into.
    Returns a new Node; the input is never mutated.
    """
    return _eta_reduce(node)


BETA_ETA_ROUND_LIMIT = 100


def beta_eta_normalize(node: Node) -> Node:
    """Reduce node to beta-eta normal form by alternating beta_reduce and eta_reduce.

    The alternation loop is a genuine necessity: eta-reduction can expose fresh
    beta-redexes (e.g. eta-contracting a func position turns an Application into
    a beta-redex), so the combined loop must iterate to a fixpoint rather than
    running each pass exactly once.

    Raises ReductionLimitError if beta_reduce internally exceeds
    BETA_REDUCTION_LIMIT steps, or if the alternation loop itself exceeds
    BETA_ETA_ROUND_LIMIT rounds (which only fires on pathological terms that
    are not strongly normalizing under beta-eta).
    Returns a new Node; the input is never mutated.
    """
    for _ in range(BETA_ETA_ROUND_LIMIT):
        after_beta = beta_reduce(node)   # may raise ReductionLimitError
        after_eta = eta_reduce(after_beta)
        if after_eta == node:
            return after_eta
        node = after_eta
    raise ReductionLimitError(
        f"beta-eta normalization exceeded {BETA_ETA_ROUND_LIMIT} rounds; "
        "term may not be strongly normalizing."
    )


# =========================
# Lambda scope resolution
# =========================

class LambdaParameterError(ParsingError):
    """Raised when a lambda parameter's name stands where no parameter can.

    A lambda binds every occurrence of its name in its scope. In three places the syntax has room
    for a plain name only: the world of ``@i``, the slash set of ``∃y/{x}``, and a constant with a
    sort annotation (``foo:Human``). A parameter cannot be put there, and leaving the name as it is
    would bind it in one part of the body and not in another, so the formula is refused. A
    ParsingError, so a caller that catches the parser's error type catches this one.
    """

    def __init__(self, name: str, where: str):
        self.args = (
            f"SCOPE_ERROR: the lambda parameter {name!r} occurs {where}, where the syntax takes a "
            f"plain name and no parameter. Rename the parameter, or the name that is meant there.",)

    def __str__(self):
        return self.args[0]


def _refuse_parameter(name: str, bound: frozenset, where: str) -> None:
    """Raise :class:`LambdaParameterError` if ``name`` is lambda-bound."""
    if name in bound:
        raise LambdaParameterError(name, where)


def _resolve(node: Node, bound: frozenset) -> Node:
    """Top-down resolver threading the frozenset of currently lambda-bound names."""
    if isinstance(node, _QuotedConstant):
        return Constant(node.name)      # quoted: the constant of that name, never a parameter
    if isinstance(node, _QuotedSortedConstant):
        return SortedConstant(node.name, node.sort)
    if isinstance(node, (LambdaVar, Number)):
        return node
    if isinstance(node, Constant):
        # A bare NAME is the parameter of that name. A constant whose name is no bare word
        # ('x', 'Alice') has a quoted text only, so it was never one.
        return LambdaVar(node.name) if node.name in bound and is_bare_constant(node.name) else node
    if isinstance(node, SortedConstant):
        if is_bare_constant(node.name):
            _refuse_parameter(node.name, bound, f"with a sort annotation ({node.name}:{node.sort})")
        return node
    if isinstance(node, (Atom, Function)):
        # The head of an application can be the parameter: λP. P(x), λfoo. P(foo(x)).
        name = node.predicate if isinstance(node, Atom) else node.name
        resolved_args = tuple(_resolve(a, bound) for a in node.args)
        if name in bound:
            result: Node = LambdaVar(name)
            for arg in resolved_args:
                result = Application(result, arg)
            return result  # zero-arg → bare LambdaVar; n-arg → left-nested Application
        return type(node)(name, resolved_args)
    if not is_dataclass(node):
        raise TypeError(f"resolve_lambda_scope: unknown node type {type(node).__name__}")
    if node._NAMES is not None:
        # The other occurrences of a name: a variable, a predicate name in argument
        # position, a nominal.
        return LambdaVar(node.name) if node.name in bound else node
    nominal = getattr(node, "nominal", None)
    if nominal is not None:
        _refuse_parameter(nominal.name, bound, f"as the world of @{nominal.name}")
    for name in getattr(node, "slashed", ()):
        _refuse_parameter(name, bound, f"in the slash set of ∃{node.variable.name}/{{…}}")
    binding = node._binding()
    if binding is None:
        # Structural: the connectives, the modal operators and Application introduce no
        # binders — recurse into every child with the same bound set.
        return node.map_children(lambda c: _resolve(c, bound))
    # The innermost binder of a name wins, whatever kind of binder it is: λ adds the name to the
    # bound set, and any other (a quantifier over objects or predicates, a counting or cardinality
    # binder, ↓) shadows an outer λ of the same name.
    inner = bound | {binding.name} if binding.kind == "lambda" else bound - {binding.name}
    return replace(node, **{binding.scope_field: _resolve(getattr(node, binding.scope_field), inner)})


def resolve_lambda_scope(node: Node) -> Node:
    """Rewrite body occurrences of lambda-bound names using lexical scope.

    After parsing, lambda parameters are LambdaVar but body occurrences keep
    their default parse types (Variable for single-letter params, Constant for a
    name, Atom for predicate-class params). This pass rewrites every occurrence of
    a lambda-bound name, whatever type the lexer gave it:

    1. Variable(name), Constant(name), Nominal(name) or PredicateTerm(name) whose name
       is lambda-bound → LambdaVar(name). The agents of ``K_a`` and ``E_{a,b}`` are such
       terms and are rewritten too.
    2. Atom(pred, args) or Function(name, args) whose pred/name is lambda-bound
       → left-nested curried Application over LambdaVar(pred/name) and the
       recursively resolved args. Zero args → bare LambdaVar.

    A constant the text wrote in quotes is the constant and is left alone: ``λfoo. P('foo')``
    applies ``P`` to the constant ``foo``. The parser runs this pass once, on the tree that
    still knows which constants were quoted; on a finished formula, a second run would take
    such a constant for the parameter.

    Scope rules — innermost binder wins:

    - Lambda(p, body): p.name is ADDED to the bound set for body.
    - Every other binder (``∀x``, ``∃≥n x``, ``|{x : …}|``, ``∃x/{y}``, ``∀P``, ``↓i``): the
      bound name is REMOVED from the bound set for its scope. It shadows any outer
      lambda of the same name; inside it, the name is the quantifier's own.

    Returns a new Node; the input is never mutated.

    Raises:
        LambdaParameterError: a lambda-bound name stands in a position that takes no parameter
            (the world of ``@i``, a slash set, a constant with a sort annotation).
    """
    return _resolve(node, frozenset())


# =========================
# Unicode rendering (parser round-trip)
# =========================
#
# These functions render any node back to a Unicode formula string that, when
# re-parsed in the matching MSFLParser mode, yields a structurally equal AST.
# Dispatch is by class name so this single block covers both the FOL nodes
# (from _fol_nodes.py) and the MSFL/lambda nodes defined above.
#
# The regular formula operators (every connective/modal that the precedence-driven
# renderers below format) self-register an OperatorSpec in OPERATORS next to their
# class definition. The renderers read OPERATORS at call time, so adding an
# operator needs NO edit here. The fixed entries below are the NON-operator
# nodes the renderers still special-case explicitly — Lambda/Application and the
# three quantifier binders — together with their formula precedences.
#
# Formula precedence — higher binds tighter — mirrors the grammar layering
# (biimplication < implication < same-level binary < prefix < atomic). Operators
# carry their precedence in their spec; these are the base (non-operator) entries:
_UNI_BASE_PREC = {
    "Lambda": 0, "Application": 0,
    "Quantifier": 4, "SortedQuantifier": 4, "SecondOrderQuantifier": 4,
    "Count": 4, "SortedCount": 4, "SlashedExists": 4,
    # PAL announcements bind like a prefix operator (their post-formula slot is
    # a prefix-level operand); they are not in the operator registry because no
    # registered fixity can express the bracket-delimited two-argument shape.
    "Announce": 4, "AnnounceDiamond": 4,
    # Group-epistemic operators E_{…}/D_{…}/C_{…} are prefix operators over a
    # variable-length agent list, which no registered fixity expresses either.
    "EverybodyKnows": 4, "DistributedKnowledge": 4, "CommonKnowledge": 4,
    # The ↓ binder: same binding tightness as a plain quantifier (it IS one,
    # structurally — see fol._hybrid_nodes.Down's docstring).
    "Down": 4,
}

# The same-level binary group (∧ ∨ ⊗ ⊕, grammar precedence 3) is identified by
# its registered fixity == 'level2' — see the dispatch in _uni()/_latex(), which
# reads it straight off the operator's spec. Membership is therefore derived from
# the registry: a new same-level operator needs no edit here. Such operators
# cannot be mixed without parentheses, and chains are left-folded.

_UNI_INFIX_COMPARE = frozenset({"=", "≠", "<", ">", "≤", "≥"})
_UNI_ARITH_OPS = frozenset({"+", "-", "*", "/"})

#: The two truth constants (the nullary atoms ``$true`` / ``$false``, and the nullary
#: atoms named like their glyphs, which are the same constants) as
#: ``(unicode glyph, LaTeX command)``.
_TRUTH_GLYPH = {"$true": ("⊤", "\\top"), "$false": ("⊥", "\\bot"),
                "⊤": ("⊤", "\\top"), "⊥": ("⊥", "\\bot")}


def _uni_prec(node) -> float:
    """Formula precedence of a node; atomic nodes (atoms, terms) default to 5.

    Regular operators read their precedence from the registry; the binders,
    Lambda and Application fall back to the fixed base table; anything else
    (atoms, terms) is atomic at 5.
    """
    cls = type(node).__name__
    spec = OPERATORS.get(cls)
    if spec is not None:
        return spec.precedence
    return _UNI_BASE_PREC.get(cls, 5)


#: The binders that enclose what is being rendered: ``(name -> kind of its innermost binder,
#: names some binder of object variables binds)``. A context variable for the reason
#: :data:`_BARE_CONSTANTS` is one.
_ENCLOSING_BINDERS: "contextvars.ContextVar[tuple]" = contextvars.ContextVar(
    "unicode_logic_kit_enclosing_binders", default=({}, frozenset()))


def _uni_scope(node, min_prec: float) -> str:
    """Render the scope of the binder ``node``, parenthesised like :func:`_uni_wrap` does."""
    binding = node._binding()
    scope = getattr(node, binding.scope_field)
    innermost, objects = _ENCLOSING_BINDERS.get()
    if binding.kind == "individual":
        objects = objects | {binding.name}
    token = _ENCLOSING_BINDERS.set(({**innermost, binding.name: binding.kind}, objects))
    try:
        s = _uni(scope)
    finally:
        _ENCLOSING_BINDERS.reset(token)
    return f"({s})" if _uni_prec(scope) < min_prec else s


def _uni_name(name: str, kind: str) -> str:
    """The bare text of a name of the given kind, refused where the text would say another thing.

    The parser gives a bare name to the innermost binder of that name, whatever kind of name the
    node holds: under ``λP.`` the predicate ``P`` reads as the parameter, and under an inner
    ``∀x`` the parameter ``x`` of an outer ``λ`` reads as the quantified variable. Such a name has
    no quoted form (only a constant has), so a node that holds one there has no text. A
    substitution of the kit renames the binder and never builds one. A key (:func:`key_text`) is no
    formula text and is never refused.

    Raises:
        ValueError: the text would bind the name, or bind it otherwise than the node does.
    """
    innermost, objects = _ENCLOSING_BINDERS.get()
    if name not in innermost or _BARE_CONSTANTS.get():
        return name
    if ((innermost[name] == "lambda") != (kind == "lambda")
            or (kind == "agent" and name in objects)):
        what = {"individual": "variable", "lambda": "lambda parameter",
                "agent": "constant agent"}.get(kind, kind)
        raise ValueError(
            f"to_unicode_str: the {what} {name!r} stands in the scope of a binder of the same name "
            f"that does not bind it, and the text of the formula would say that it does. Rename the "
            f"binder or the {what}; substitute() and beta_reduce() rename a binder themselves.")
    return name


def _uni_agent(agent) -> Optional[str]:
    """The name an agent term is written by in a subscript, or ``None`` for a term that is no name.

    ``K_a`` carries the name of a variable, a parameter or a constant. Any other term (a function
    application that a beta-reduction put there, a constant with its sort) is written whole, in
    braces, never by its head symbol: ``K_{father(alice)}``. The grammar has no such subscript, so
    the text does not read back as another formula.
    """
    if isinstance(agent, str):
        return agent
    if type(agent) is Constant:
        return _uni_name(agent.name, "agent")
    if agent._NAMES is not None and not agent._child_nodes() and not hasattr(agent, "sort"):
        return _uni_name(agent.name, agent._NAMES[0])
    return None


def _uni_wrap(node, min_prec: float) -> str:
    """Render node, parenthesising it when it binds looser than the slot allows."""
    s = _uni(node)
    return f"({s})" if _uni_prec(node) < min_prec else s


def _uni_level2_child(node, parent_cls: str, side: str) -> str:
    """Render a same-level (∧ ∨ ⊗ ⊕) operand with no-mixing / left-assoc parens.

    Left operand: a same-class chain stays flat (a ∧ b ∧ c); a different
    same-level operator is parenthesised (no silent mixing). Right operand:
    any same-level node is parenthesised, since the parser left-folds chains.
    """
    s = _uni(node)
    p = _uni_prec(node)
    if side == "left":
        need = p < 3 or (p == 3 and type(node).__name__ != parent_cls)
    else:
        need = p < 4
    return f"({s})" if need else s


def _uni_atom(node) -> str:
    """Render an Atom: infix comparison, nullary predicate, or applied predicate."""
    if node.predicate in _UNI_INFIX_COMPARE and len(node.args) == 2:
        return f"{_uni_term(node.args[0])} {node.predicate} {_uni_term(node.args[1])}"
    if not node.args and node.predicate in _TRUTH_GLYPH:
        # The truth constants, which every unicode grammar mode reads back.
        return _TRUTH_GLYPH[node.predicate][0]
    name = _uni_name(node.predicate, "predicate")
    if not node.args:
        return name
    return f"{name}(" + ", ".join(_uni_term(a) for a in node.args) + ")"


def _uni_term_prec(node) -> int:
    """Arithmetic term precedence: + - → 1, * / → 2, everything atomic → 3."""
    if (type(node).__name__ == "Function"
            and node.name in _UNI_ARITH_OPS and len(node.args) == 2):
        return 2 if node.name in ("*", "/") else 1
    return 3


def _uni_term_wrap(node, parent_prec: int, is_right: bool) -> str:
    """Render an arithmetic operand, parenthesising per left-associative precedence."""
    s = _uni_term(node)
    p = _uni_term_prec(node)
    need = p < parent_prec or (p == parent_prec and is_right)
    return f"({s})" if need else s


def _uni_spine(node):
    """Uncurry a left-nested Application into (head, [arg0, arg1, …])."""
    args = []
    n = node
    while isinstance(n, Application):
        args.append(n.arg)
        n = n.func
    args.reverse()
    return n, args


#: Whether the rendering in progress writes every constant by its bare name (the key
#: of an atom, see :func:`key_text`) instead of by the text that reads back as it. A
#: context variable and not a parameter: a rendering recurses through methods of
#: several node modules (modal, linear, ...) that call ``to_unicode_str()`` on their
#: children, and a parameter would be lost there.
_BARE_CONSTANTS = contextvars.ContextVar("unicode_logic_kit_bare_constants", default=False)


def key_text(node) -> str:
    """The text of ``node`` used as a KEY: ``to_unicode_str()`` with every constant
    written by its bare name.

    ``Node.to_unicode_str()`` is the text of a formula, and a constant whose name
    does not read back bare is written in quotes there (``P('a')``). A route that
    names an atom, a model entry, a sort order or a target identifier by the printed
    text of an atom needs the name of the constant instead, as it was before the
    quoted form existed: a user types ``"P(a)"`` as the key of the atom ``P`` over
    the domain element ``a``, and the identifier of a target is derived from that
    text. Use this function wherever the text is stored, looked up, compared,
    sorted, hashed or turned into a name; use ``to_unicode_str()`` wherever it is
    shown to a person as a formula or handed to the parser.

    The two renderings are one code path and differ ONLY in the text of
    ``Constant`` and ``SortedConstant`` names, so for a node whose constants all
    read back bare they are the same string. Here a name is written as it is and is
    never refused (the empty name is written as nothing, as it always was).

    The setting is a context variable that is restored when the call ends, however it
    ends, so a rendering that is running is not disturbed by a call to this
    function, nor this call by a rendering.
    """
    token = _BARE_CONSTANTS.set(True)
    try:
        return node.to_unicode_str()
    finally:
        _BARE_CONSTANTS.reset(token)


def _constant_name_text(name) -> str:
    """The text of the name of a constant in the rendering that is running.

    Under a ``λ`` of its name a constant is quoted although its bare name is a word: ``λfoo. P(foo)``
    applies ``P`` to the parameter and ``λfoo. P('foo')`` to the constant.
    """
    if _BARE_CONSTANTS.get():
        return name
    text = constant_text(name)
    if text == name and _ENCLOSING_BINDERS.get()[0].get(name) == "lambda":
        return f"'{name}'"
    return text


def _uni_term(node) -> str:
    """Render a node occurring in term (argument) position.

    Higher-order applications produced by scope resolution (e.g. foo(x) under
    λfoo, parsed as a Function then rewritten to Application(LambdaVar, …)) are
    rendered back as function-call syntax so they re-parse and re-resolve to the
    same node.

    A ``Constant`` or ``SortedConstant`` is written by ``constant_text``: bare when
    its name reads back as that constant, in quotes when it does not (``'k2'``,
    ``'Alice'``, ``'G-910'``), and a name that has no text is refused. ``key_text``
    switches this one place to the bare name. A variable, a lambda variable, a
    predicate term and the head of a function or of an application keep printing
    their name as it is.
    """
    cls = type(node).__name__
    if cls == "Constant":
        return _constant_name_text(node.name)
    if cls in ("Variable", "LambdaVar", "PredicateTerm"):
        return _uni_name(node.name, node._NAMES[0])
    if cls == "Number":
        return _number_text(node.value)
    if cls == "SortedConstant":
        return f"{_constant_name_text(node.name)}:{node.sort}"
    if cls == "Measure":
        # μ(entity, dimension) — a measure-function term.
        return f"μ({_uni_term(node.entity)}, {_uni_term(node.dimension)})"
    if cls == "Cardinality":
        # |{v : φ}| — a set-cardinality term; φ renders at the full formula level.
        return "|{" + node.variable.name + " : " + _uni_scope(node, 0) + "}|"
    if cls == "SortedCardinality":
        # |{v:S : φ}| — a sort-restricted set-cardinality term.
        return ("|{" + node.variable.name + ":" + node.sort + " : "
                + _uni_scope(node, 0) + "}|")
    if cls == "Function":
        if node.name in _UNI_ARITH_OPS and len(node.args) == 2:
            p = _uni_term_prec(node)
            left = _uni_term_wrap(node.args[0], p, is_right=False)
            right = _uni_term_wrap(node.args[1], p, is_right=True)
            return f"{left} {node.name} {right}"
        return (f"{_uni_name(node.name, 'function')}("
                + ", ".join(_uni_term(a) for a in node.args) + ")")
    if cls == "Application":
        head, args = _uni_spine(node)
        if isinstance(head, (LambdaVar, Variable, Constant)) and args:
            return (f"{_uni_name(head.name, head._NAMES[0])}("
                    + ", ".join(_uni_term(a) for a in args) + ")")
        return f"({_uni(node.func)})({_uni(node.arg)})"
    # Atoms / other formula nodes are not valid terms; best-effort fall-through.
    return _uni(node)


def _uni(node) -> str:
    """Render node as a formula-level Unicode string (no surrounding parens)."""
    cls = type(node).__name__

    if cls in ("Variable", "LambdaVar", "Constant", "Number", "SortedConstant",
               "Function", "Measure", "Cardinality", "SortedCardinality",
               "PredicateTerm"):
        return _uni_term(node)
    if cls == "Atom":
        return _uni_atom(node)

    # Regular operators are driven entirely by the registry: the spec's fixity
    # selects the operand arrangement and spec.unicode supplies the glyph/prefix.
    spec = OPERATORS.get(cls)
    if spec is not None:
        fix = spec.fixity
        if fix == "prefix":
            # Prefix (¬ and the prefix modal/temporal ops) bind like ¬: operand
            # wrapped at the prefix level.
            return spec.unicode + _uni_wrap(node.formula, 4)
        if fix == "agent_prefix":
            # K_<agent> / B_<agent>: glyph, the agent, space, then wrapped operand.
            # The agent is a term (Variable/Constant); a bare string is also accepted.
            agent = _uni_agent(node.agent)
            if agent is None:
                agent = "{" + _uni_term(node.agent) + "}"
            return f"{spec.unicode}{agent} " + _uni_wrap(node.formula, 4)
        if fix == "binary_until":
            # Ⓤ right-assoc: left slot same_level_ops (≥3), right slot until (≥2.5).
            return f"{_uni_wrap(node.left, 3)} {spec.unicode} {_uni_wrap(node.right, 2.5)}"
        if fix == "binary_iff":
            # ↔ right-assoc: left slot is implication (≥2), right slot biimplication (≥1)
            return f"{_uni_wrap(node.left, 2)} {spec.unicode} {_uni_wrap(node.right, 1)}"
        if fix == "binary_implies":
            # → right-assoc: left slot same_level_ops (≥3), right slot implication (≥2)
            return f"{_uni_wrap(node.left, 3)} {spec.unicode} {_uni_wrap(node.right, 2)}"
        if fix == "level2":
            left = _uni_level2_child(node.left, cls, "left")
            right = _uni_level2_child(node.right, cls, "right")
            return f"{left} {spec.unicode} {right}"

    if cls == "Quantifier":
        return f"{node.type}{node.variable.name} " + _uni_scope(node, 4)
    if cls == "Count":
        # ∃≥n / ∃≤n / ∃=n x  body  (binds as tightly as a quantifier).
        return (f"{_COUNT_OPS[node.op]}{node.n.value} {node.variable.name} "
                + _uni_scope(node, 4))
    if cls == "SortedCount":
        # ∃≥n / ∃≤n / ∃=n x:S  body  (sorted counting quantifier).
        return (f"{_COUNT_OPS[node.op]}{node.n.value} {node.variable.name}:{node.sort} "
                + _uni_scope(node, 4))
    if cls == "SlashedExists":
        # ∃x/{y, z}  body  (IF-logic slashed existential; binds like a quantifier).
        return (f"∃{node.variable.name}/{{{', '.join(node.slashed)}}} "
                + _uni_scope(node, 4))
    if cls == "Nominal":
        # A hybrid nominal renders as its bare (NAME-legal) name.
        return _uni_name(node.name, "nominal")
    if cls == "Down":
        # ↓x.body  (binds as tightly as a quantifier — see _UNI_BASE_PREC; the
        # "." separator mirrors the grammar and Lambda's own "λx. body").
        return f"↓{node.variable.name}." + _uni_scope(node, 4)
    if cls == "One":
        # The multiplicative unit of the linear mode.
        return "𝟙"
    if cls == "Top":
        # The additive truth of the linear mode.
        return "⊤"
    if cls == "Zero":
        # The additive falsity of the linear mode.
        return "𝟘"
    if cls in ("Announce", "AnnounceDiamond",
               "EverybodyKnows", "DistributedKnowledge", "CommonKnowledge"):
        # PAL announcements ([φ!]ψ / ⟨φ!⟩ψ) and the group-epistemic prefixes
        # (E_{a,b} φ …) render via their own methods; precedence for the
        # enclosing slot comes from _UNI_BASE_PREC above.
        return node.to_unicode_str()
    if cls == "Dependence":
        # The dependence atom =(t1, …, tn); terms render at the term level.
        return "=(" + ", ".join(_uni_term(a) for a in node.args) + ")"
    if cls == "SortedQuantifier":
        return f"{node.type}{node.variable.name}:{node.sort} " + _uni_scope(node, 4)
    if cls == "SecondOrderQuantifier":
        # Arity is NOT printed: it is re-inferred from the body on re-parse, so
        # printing it would break the round-trip. e.g. ∀P P(x, y).
        return f"{node.type}{node.predicate} " + _uni_scope(node, 4)

    if cls == "Lambda":
        # Body extends rightward through the whole formula; never wrapped here.
        return f"λ{node.param.name}. " + _uni_scope(node, 0)
    if cls == "Application":
        # (func)(arg): both sides are delimited by parens in the grammar.
        return f"({_uni(node.func)})({_uni(node.arg)})"

    raise TypeError(f"to_unicode_str: unknown node type {cls}")


# =========================
# LaTeX rendering
# =========================
#
# Mirrors the Unicode renderer above but emits LaTeX math-mode markup. It reuses
# the same precedence machinery (the operator registry and _uni_prec) so the
# parenthesisation is identical; only the operator markup (spec.latex) and term
# formatting differ. Output is not parseable by MSFLParser (so no round-trip),
# hence tests assert on exact strings.

# The LaTeX markup for every regular operator now lives in its OperatorSpec.latex
# (read at call time below), so the per-operator LaTeX glyph tables are gone.
# Only the term-level / quantifier-level tables — which are NOT driven by the
# operator registry — remain here.

_LATEX_COMPARE = {
    "=": "=", "≠": "\\neq", "<": "<", ">": ">", "≤": "\\leq", "≥": "\\geq",
}

_LATEX_ARITH = {"+": "+", "-": "-", "*": "\\cdot", "/": "/"}

_LATEX_QUANT = {"∀": "\\forall", "∃": "\\exists"}


#: The ten characters LaTeX does not read as themselves, and what writes each in math mode.
_LATEX_SPECIALS = str.maketrans({
    "\\": "\\backslash ", "{": "\\{", "}": "\\}", "$": "\\$", "&": "\\&", "#": "\\#",
    "%": "\\%", "_": "\\_", "^": "\\hat{\\ }", "~": "\\tilde{\\ }",
})


def _latex_escape(name: str) -> str:
    """A symbol name as LaTeX math-mode text, with every LaTeX special escaped.

    Every place that writes a name of the formula writes it through this function: a constant (in
    quotes it may hold any character, ``'50% off'``), and also a variable, a predicate
    (``Has_bond_to``), a function, a sort, an agent and a nominal. Left bare, ``%`` would
    turn the rest of the formula into a comment and ``_`` would be the subscript operator.
    """
    return name.translate(_LATEX_SPECIALS)


def _latex_agent(agent) -> str:
    """An agent term as the text of a subscript: its name, or the whole term when it is no name."""
    if isinstance(agent, str):
        return _latex_escape(agent)
    return _latex_term(agent)


def _latex_wrap(node, min_prec: float) -> str:
    s = _latex(node)
    return f"({s})" if _uni_prec(node) < min_prec else s


def _latex_level2_child(node, parent_cls: str, side: str) -> str:
    s = _latex(node)
    p = _uni_prec(node)
    if side == "left":
        need = p < 3 or (p == 3 and type(node).__name__ != parent_cls)
    else:
        need = p < 4
    return f"({s})" if need else s


def _latex_term(node) -> str:
    cls = type(node).__name__
    if cls in ("Variable", "LambdaVar", "Constant", "PredicateTerm"):
        return _latex_escape(node.name)
    if cls == "Number":
        return _number_text(node.value)
    if cls == "SortedConstant":
        return f"{_latex_escape(node.name)}{{:}}\\mathrm{{{_latex_escape(node.sort)}}}"
    if cls == "Measure":
        return f"\\mu({_latex_term(node.entity)}, {_latex_term(node.dimension)})"
    if cls == "Cardinality":
        return ("\\lvert\\{" + _latex_escape(node.variable.name) + " : "
                + _latex(node.formula) + "\\}\\rvert")
    if cls == "SortedCardinality":
        return ("\\lvert\\{" + _latex_escape(node.variable.name)
                + "{:}\\mathrm{" + _latex_escape(node.sort) + "} : "
                + _latex(node.formula) + "\\}\\rvert")
    if cls == "Function":
        if node.name in _UNI_ARITH_OPS and len(node.args) == 2:
            p = _uni_term_prec(node)
            left = node.args[0]
            right = node.args[1]
            ls = _latex_term(left)
            rs = _latex_term(right)
            if _uni_term_prec(left) < p:
                ls = f"({ls})"
            if _uni_term_prec(right) < p or (_uni_term_prec(right) == p):
                rs = f"({rs})"
            return f"{ls} {_LATEX_ARITH[node.name]} {rs}"
        return f"{_latex_escape(node.name)}(" + ", ".join(_latex_term(a) for a in node.args) + ")"
    if cls == "Application":
        head, args = _uni_spine(node)
        if isinstance(head, (LambdaVar, Variable, Constant)) and args:
            return f"{_latex_escape(head.name)}(" + ", ".join(_latex_term(a) for a in args) + ")"
        return f"({_latex(node.func)})({_latex(node.arg)})"
    return _latex(node)


def _latex_atom(node) -> str:
    if node.predicate in _UNI_INFIX_COMPARE and len(node.args) == 2:
        return f"{_latex_term(node.args[0])} {_LATEX_COMPARE[node.predicate]} {_latex_term(node.args[1])}"
    if not node.args and node.predicate in _TRUTH_GLYPH:
        return _TRUTH_GLYPH[node.predicate][1]
    name = _latex_escape(node.predicate)
    if not node.args:
        return name
    return f"{name}(" + ", ".join(_latex_term(a) for a in node.args) + ")"


def _latex(node) -> str:
    """Render node as a LaTeX math-mode string (no surrounding parens)."""
    cls = type(node).__name__

    if cls in ("Variable", "LambdaVar", "Constant", "Number", "SortedConstant",
               "Function", "Measure", "Cardinality", "SortedCardinality",
               "PredicateTerm"):
        return _latex_term(node)
    if cls == "Atom":
        return _latex_atom(node)

    # Regular operators are driven entirely by the registry: the spec's fixity
    # selects the operand arrangement and spec.latex supplies the markup (already
    # including any trailing space for the prefix forms).
    spec = OPERATORS.get(cls)
    if spec is not None:
        fix = spec.fixity
        if fix == "prefix":
            return spec.latex + _latex_wrap(node.formula, 4)
        if fix == "agent_prefix":
            agent = node.agent.name if type(node.agent).__name__ == "Nominal" else node.agent
            return f"{spec.latex}_{{{_latex_agent(agent)}}} " + _latex_wrap(node.formula, 4)
        if fix == "binary_until":
            return f"{_latex_wrap(node.left, 3)} {spec.latex} {_latex_wrap(node.right, 2.5)}"
        if fix == "binary_iff":
            return f"{_latex_wrap(node.left, 2)} {spec.latex} {_latex_wrap(node.right, 1)}"
        if fix == "binary_implies":
            return f"{_latex_wrap(node.left, 3)} {spec.latex} {_latex_wrap(node.right, 2)}"
        if fix == "level2":
            left = _latex_level2_child(node.left, cls, "left")
            right = _latex_level2_child(node.right, cls, "right")
            return f"{left} {spec.latex} {right}"

    if cls == "Quantifier":
        return (f"{_LATEX_QUANT[node.type]} {_latex_escape(node.variable.name)}\\, "
                + _latex_wrap(node.formula, 4))
    if cls == "Count":
        rel = {"ge": "\\geq", "le": "\\leq", "eq": "="}[node.op]
        return (f"\\exists^{{{rel} {node.n.value}}} {_latex_escape(node.variable.name)}\\, "
                + _latex_wrap(node.formula, 4))
    if cls == "SortedCount":
        rel = {"ge": "\\geq", "le": "\\leq", "eq": "="}[node.op]
        return (f"\\exists^{{{rel} {node.n.value}}} {_latex_escape(node.variable.name)}"
                f"{{:}}\\mathrm{{{_latex_escape(node.sort)}}}\\, "
                + _latex_wrap(node.formula, 4))
    if cls == "SlashedExists":
        slashed = ", ".join(_latex_escape(n) for n in node.slashed)
        return (f"\\exists {_latex_escape(node.variable.name)} / \\{{{slashed}\\}}\\, "
                + _latex_wrap(node.formula, 4))
    if cls == "Nominal":
        return f"\\mathsf{{{_latex_escape(node.name)}}}"
    if cls == "Down":
        return (f"\\downarrow {_latex_escape(node.variable.name)}.\\, "
                + _latex_wrap(node.formula, 4))
    if cls == "One":
        return "\\mathbf{1}"
    if cls == "Top":
        return "\\top"
    if cls == "Zero":
        return "\\mathbf{0}"
    if cls in ("Announce", "AnnounceDiamond",
               "EverybodyKnows", "DistributedKnowledge", "CommonKnowledge"):
        # PAL announcements and group-epistemic prefixes render via their own
        # LaTeX methods.
        return node.to_latex()
    if cls == "Dependence":
        return "{=}(" + ", ".join(_latex_term(a) for a in node.args) + ")"
    if cls == "SortedQuantifier":
        return (f"{_LATEX_QUANT[node.type]} {_latex_escape(node.variable.name)}"
                f"{{:}}\\mathrm{{{_latex_escape(node.sort)}}}\\, "
                + _latex_wrap(node.formula, 4))
    if cls == "SecondOrderQuantifier":
        # Arity is not rendered (mirrors the Unicode renderer). e.g. \forall P\, P(x).
        return (f"{_LATEX_QUANT[node.type]} {_latex_escape(node.predicate)}\\, "
                + _latex_wrap(node.formula, 4))

    if cls == "Lambda":
        return f"\\lambda {_latex_escape(node.param.name)}.\\, " + _latex(node.body)
    if cls == "Application":
        return f"({_latex(node.func)})({_latex(node.arg)})"

    raise TypeError(f"to_latex: unknown node type {cls}")


# =========================
# Registry extension
# =========================

NODE_CLASSES.update({
    "SortedQuantifier": SortedQuantifier,
    "SortedConstant": SortedConstant,
    "SortedCount": SortedCount,
    "SortedCardinality": SortedCardinality,
    "WeakConjunction": WeakConjunction,
    "WeakDisjunction": WeakDisjunction,
    "StrongConjunction": StrongConjunction,
    "StrongDisjunction": StrongDisjunction,
    "LukNegation": LukNegation,
    "LukImplication": LukImplication,
    "LukEquivalence": LukEquivalence,
    "LambdaVar": LambdaVar,
    "Lambda": Lambda,
    "Application": Application,
})


# =========================
# MSFL Reductions
# =========================

def _keep_sort_guards_free(node: Node) -> Node:
    """``node`` with every predicate quantifier renamed that would capture the guard of a sort.

    A reduction of sorted nodes writes the sort ``S`` as the unary predicate ``S``: ``∀x:S φ``
    becomes ``∀x (S(x) → φ)``. Inside the scope of ``∀S`` that guard would be the bound predicate and
    not the sort, and the reduced formula would have another truth value. The bound name is the
    quantifier's own, so it is renamed (``∀S_0``), and only where a sort of its name stands in its
    scope. Every reduction that writes a guard starts here: :func:`to_fol` and
    :func:`lower_counting`.
    """
    taken = set(symbol_names(node))

    def rec(current: Node) -> Node:
        binding = current._binding()
        if binding is not None and binding.kind == "predicate":
            scope = getattr(current, binding.scope_field)
            if any(getattr(inner, "sort", None) == binding.name for inner in scope.walk()):
                fresh = _fresh_bound_name("predicate", binding.name, frozenset(taken))
                taken.add(fresh)
                current = _with_bound_name(
                    current, fresh, _rename_symbol(scope, ("predicate", binding.name), fresh))
        return current.map_children(rec)

    return rec(node) if any(isinstance(n, _SORTED_NODE_TYPES) for n in node.walk()) else node


def _reduce_nl_nodes(n: Node) -> Node:
    """Reduce the natural-language nodes with a classical reading to plain FOL.

    ``Contrast`` is truth-functionally conjunction (its own contract; the Z3 /
    Prover9 / TPTP exports already lower it as ``And``), and ``Count`` carries the
    standard distinct-witnesses expansion (:meth:`Count._expand`, the same one its
    first-order exports use). ``Cardinality`` is deliberately NOT reduced here —
    set cardinality has no first-order counterpart, so it must keep raising at the
    first-order boundary rather than being silently mistranslated.
    """
    n = n.map_children(_reduce_nl_nodes)
    if isinstance(n, Contrast):
        return And(n.left, n.right)
    if isinstance(n, Count):
        # The expansion is built from the already-reduced matrix, but it wraps it
        # in fresh classical structure only, so one more pass is not needed.
        return n._expand()
    return n


def subsort_axioms(signature: "Signature") -> Tuple[Node, ...]:
    """Return one ``∀x (S(x) → T(x))`` sentence per DIRECT subsort edge ``S < T``.

    The subsort counterpart of :func:`nonempty_sort_axioms`, under the SAME
    contract: a caller deciding sorted input against a
    :class:`~unicode_logic_kit.fol.signature.Signature` that declares subsorts
    adds these as their OWN extra, top-level, never-negated assumptions --
    premises for a validity/entailment check, extra conjuncts for a
    satisfiability check -- e.g.
    ``api.prove(goal, [*premises, *subsort_axioms(sig)])``. They are never
    folded into :func:`to_fol`'s per-formula translation: an axiom conjoined
    onto the formula being PROVED becomes something the prover has to prove
    too, and ``∀x (S(x) → T(x))`` is not valid, so every validity check would
    come back refuted.

    ``S``/``T`` are the same 1-ary guard predicate names
    :meth:`SortedQuantifier._relativize` uses for sort membership, so the
    axioms constrain exactly the predicates a relativised formula reads,
    nothing else. Only DIRECT edges are emitted: a transitive edge ``S < U``
    via ``S < T < U`` follows by chaining the two implications. Deterministic
    ``(child, parent)`` order; an empty tuple for a signature without
    subsorts. Duck-typed: only ``signature.subsorts`` is read.
    """
    x = Variable("x")
    return tuple(Quantifier("∀", x, Implies(Atom(child, (x,)), Atom(parent, (x,))))
                 for child in sorted(signature.subsorts)
                 for parent in sorted(signature.subsorts[child]))


def signature_axioms(signature: "Signature") -> Tuple[Node, ...]:
    """Return everything a :class:`~unicode_logic_kit.fol.signature.Signature` asserts, as plain FOL sentences.

    A signature that declares sorts, constant sorts, function ranks and subsort
    edges says more than a decision procedure reads from the formulas alone. This
    function writes those declarations down, in the vocabulary of the one-universe
    reading of sorts (a sort ``S`` is the non-empty extension of the unary
    predicate ``S``; see :func:`sort_membership_axioms`), so that a caller can add
    them to the premises of ``premises ⊨ goal`` and ask the question the
    signature asks. The sentences, in this order (each family sorted by name):

    1. ``∃x S(x)`` for every sort the signature names: the sorts it lists, the
       sorts of its constants, the argument and result sorts of its functions
       and the argument sorts of its predicates, and both ends of a subsort edge.
    2. :func:`subsort_axioms`: ``∀x (S(x) → T(x))`` for every direct edge
       ``S < T``.
    3. ``S(c)`` for every constant ``c`` declared with sort ``S``.
    4. ``∀x1 … ∀xn (S1(x1) ∧ … ∧ Sn(xn) → S(f(x1, …, xn)))`` for every function
       ``f`` declared with result sort ``S`` and argument sorts ``S1 … Sn``. An
       argument position declared without a sort contributes no guard, a function
       declared without a result sort contributes no sentence, and a nullary
       function gives ``S(f)``.

    A predicate's declared argument sorts give NO sentence. Under the one-universe
    reading a predicate is a relation over the whole universe and may hold of
    anything, whatever sort its arguments were declared with: ``P: A`` does not
    say ``∀x (P(x) → A(x))``, and a sentence saying so would be a different
    question. The relativisation of a sorted theory to plain first-order logic
    needs non-emptiness of the sorts and closure of the declared functions, and
    nothing about predicates.

    The contract is that of :func:`nonempty_sort_axioms` and
    :func:`subsort_axioms`: the sentences are background facts that a caller adds
    as its own top-level, never-negated assumptions (premises for an entailment,
    extra asserted conjuncts for a satisfiability question). ``api.prove`` and
    ``api.countermodel`` add them when given ``signature=``. Duck-typed: the
    ``sorts``, ``predicates``, ``functions``, ``constants`` and ``subsorts``
    attributes are read. An empty tuple for an empty signature.

    Returns:
        The sentences, with exact repetitions removed.
    """
    named = set(signature.sorts)
    for predicate in signature.predicates.values():
        named.update(s for s in (predicate.arg_sorts or ()) if s is not None)
    for function in signature.functions.values():
        named.update(s for s in (function.arg_sorts or ()) if s is not None)
        if function.result_sort is not None:
            named.add(function.result_sort)
    for constant in signature.constants.values():
        if constant.sort is not None:
            named.add(constant.sort)
    for child, parents in signature.subsorts.items():
        named.add(child)
        named.update(parents)

    x = Variable("x")
    sentences: List[Node] = [Quantifier("∃", x, Atom(sort, (x,))) for sort in sorted(named)]
    sentences.extend(subsort_axioms(signature))
    for name in sorted(signature.constants):
        sort = signature.constants[name].sort
        if sort is not None:
            sentences.append(Atom(sort, (Constant(name),)))
    for name in sorted(signature.functions):
        function = signature.functions[name]
        if function.result_sort is None:
            continue
        arguments = [Variable(f"x{i + 1}") for i in range(function.arity)]
        term = Function(name, tuple(arguments)) if arguments else Constant(name)
        body: Node = Atom(function.result_sort, (term,))
        guards = [Atom(sort, (argument,))
                  for sort, argument in zip(function.arg_sorts or (), arguments)
                  if sort is not None]
        if guards:
            guard: Node = guards[0]
            for extra in guards[1:]:
                guard = And(guard, extra)
            body = Implies(guard, body)
        for argument in reversed(arguments):
            body = Quantifier("∀", argument, body)
        sentences.append(body)

    unique: List[Node] = []
    for sentence in sentences:
        if sentence not in unique:
            unique.append(sentence)
    return tuple(unique)


def to_fol(node: Node, include_sort_facts: bool = False) -> Node:
    """Reduce an MSFL (or plain FOL) node to a purely classical FOL node.

    Three-phase reduction:

    1. to_msfol() — replaces Łukasiewicz operators with classical boolean
       counterparts (And/Or/Not/Implies/Iff); sort annotations are preserved.
    2. _relativize() — replaces SortedQuantifier with a guarded plain
       Quantifier; replaces SortedConstant with a plain Constant and collects
       sort-membership atoms as a side-effect. A predicate quantifier with the
       name of a sort (``∀S … ∀x:S φ``) is renamed first, because it would bind
       the guard ``S(x)`` (``∀S_0 … ∀x (S(x) → φ)``).
    3. _reduce_nl_nodes() — collapses ``Contrast`` to ``And`` and expands
       ``Count`` (including a relativized ``SortedCount``) via the
       distinct-witnesses encoding, so the returned node honours the
       "classical FOL constructs only" contract for those inputs too.

    Background facts about sorts are deliberately NOT folded in here, because
    this reduction is polarity-blind: sort non-emptiness and a Signature's
    subsort edges come from :func:`nonempty_sort_axioms` and
    :func:`subsort_axioms`, which a caller adds as separate premises.

    Args:
        node: any Node (MSFL or classical FOL).
        include_sort_facts: if True, deduplicated sort-membership atoms are
            conjoined as a prefix block at the top level. Dedup is by
            (sort-predicate, constant-name) in first-occurrence order.

    Returns:
        A Node built from classical FOL constructs only.
    """
    msfol = _keep_sort_guards_free(node.to_msfol())
    facts: list = []
    fol = _reduce_nl_nodes(msfol._relativize(facts))
    if include_sort_facts and facts:
        seen: set = set()
        dedup = []
        for f in facts:
            key = (f.predicate, f.args[0].name)
            if key not in seen:
                seen.add(key)
                dedup.append(f)
        conj = dedup[0]
        for f in dedup[1:]:
            conj = And(conj, f)
        fol = And(conj, fol)
    return fol


# =========================
# Sort non-emptiness axioms
# =========================

#: The four many-sorted node types that carry a ``.sort: str`` field — the
#: same set :func:`~unicode_logic_kit.atp.finite_domain.lower_msfol` scans for.
_SORTED_NODE_TYPES = (SortedQuantifier, SortedConstant, SortedCount, SortedCardinality)


def nonempty_sort_axioms(*sentences: Node, avoid_names=()) -> Tuple[Node, ...]:
    """Return one ``∃x (S(x))`` sentence per distinct sort name in ``sentences``.

    Many-sorted FOL (MSFOL), by convention, never gives a sort an EMPTY
    universe (see the classical-reasoning guide's many-sorted section, and
    :func:`~unicode_logic_kit.semantics.modelfinder._nonempty_subsets`, which
    enumerates only non-empty subsets of the domain as a sort's universe).
    ``to_fol``'s own relativisation above — ``∀x:S φ`` becomes
    ``∀x (S(x) → φ)``, ``∃x:S φ`` becomes ``∃x (S(x) ∧ φ)`` — carries NO such
    guarantee by itself: a classical decision procedure remains free to make
    ``S`` empty, which makes every ``∀x:S φ`` vacuously TRUE and can turn an
    otherwise-valid many-sorted entailment into a spurious countermodel (an
    empty-sort "model" no legal MSFOL structure would ever be), or turn a
    genuinely unsatisfiable many-sorted theory satisfiable.

    This is the ONE place that gap is closed, factored out of
    :func:`~unicode_logic_kit.atp.finite_domain.lower_msfol` (the ASP/CP
    backends' own many-sorted front door, which builds exactly these
    sentences) so every OTHER route deciding sorted input through ``to_fol``
    — directly, or via a node's own ``to_z3``/``to_prover9``/``to_tptp``
    auto-reduction — can reuse the identical construction instead of
    drifting apart. A caller must add the returned sentences as their OWN
    extra, top-level, NEVER-negated assumptions alongside whatever it is
    deciding — on the premise side for a validity/entailment check (an extra
    assumption the goal may rely on), as an extra asserted conjunct for a
    satisfiability/model-finding check — and never fold them INSIDE the
    per-formula translation itself: ``to_fol``/``to_z3``/``to_prover9``/
    ``to_tptp`` are polarity-blind (the very same node translates the same
    way whether it sits under a positive or a negated position), so an extra
    existential planted inside one of them would land under the WRONG
    polarity whenever the sorted node is itself under a negation, and would
    be duplicated once per occurrence of the sort besides.

    Every one of the four many-sorted node types (:class:`SortedQuantifier`,
    :class:`SortedConstant`, :class:`SortedCount`, :class:`SortedCardinality`)
    carries a ``.sort: str`` field; this walks every sentence for all four,
    collecting distinct sort names in first-occurrence order (stable, so
    re-running this on the same input returns the same sentences in the same
    order), and returns one bound sentence ``∃x (S(x))`` per name — using the
    SAME predicate name ``to_fol``'s own relativisation uses for that sort's
    guard atom, so asserting this alongside the relativised sentences
    constrains exactly the predicate they read, nothing else.

    Returns an EMPTY tuple when no sentence contains any of the four sorted
    node types — the same no-op signal :func:`lower_msfol` uses to guarantee
    a fully unsorted caller sees byte-identical solver input.

    The witness variable is named by
    :func:`~unicode_logic_kit.fol._identifiers.fresh_variables` (``x0``, ``x1``,
    … skipping every name the input uses, of every kind: a predicate, a
    function, a constant and a sort are skipped as well as a variable). Until
    0.28.2 it was ``_msfol_<Sort>_witness``, which the kit's OWN parser rejects
    — VARIABLE is one letter plus digits — so an axiom this function returned
    could be printed but not read back, and ``api.parse_any`` said no to text
    the kit had just written. The sort is still visible in the axiom: the guard
    atom is the sort predicate itself (``∃x0 Human(x0)``).

    A sort named like the witness would make ``∃x0 x0(x0)``, which a text with
    one namespace for variables and predicates (SMT-LIB, where cvc5 ends the
    process on it) cannot say, so the witness is fresh against the sorts too.
    ``avoid_names`` adds names that the CALLER knows and the sentences do not
    hold (the other formulas of the problem, when the axioms are asked for
    apart from them); the default is none.
    """
    sort_names: List[str] = []
    for s in sentences:
        for node in s.walk():
            if isinstance(node, _SORTED_NODE_TYPES) and node.sort not in sort_names:
                sort_names.append(node.sort)
    witnesses = fresh_variables(len(sort_names),
                                avoid=symbol_names(*sentences) | frozenset(avoid_names))
    return tuple(
        Quantifier("∃", Variable(witness), Atom(name, (Variable(witness),)))
        for name, witness in zip(sort_names, witnesses)
    )


def sort_membership_axioms(*sentences: Node) -> Tuple[Node, ...]:
    """Return the atom ``S(c)`` for every distinct sorted constant ``c:S`` in ``sentences``.

    What a sort IS in this kit, stated once. There is ONE universe. A sort ``S``
    is the extension of the unary predicate ``S`` -- the sort and the predicate
    of that name are one symbol -- and it is never empty. Sorts may overlap. A
    sorted quantifier ``∀x:S φ`` ranges over ``S``, an unsorted one over
    everything. A sorted constant ``c:S`` denotes an element of ``S``; a constant
    written with two sorts lies in both, and ``c:S`` here and plain ``c`` there
    are one constant. An unsorted constant and the value of a function may be
    any element. That is what the finite model finder
    (:mod:`~unicode_logic_kit.semantics.modelfinder`) enumerates.

    :func:`to_fol` writes the first half of that: ``∀x:S φ`` becomes
    ``∀x (S(x) → φ)`` and ``c:S`` becomes ``c``. :func:`nonempty_sort_axioms`
    states that no sort is empty. THIS function states the remaining fact, that
    a sorted constant is in its sort. Without it the reduction forgets the
    annotation altogether, and ``∀x:Human Mortal(x) ⊢ Mortal(socrates:Human)``
    has the countermodel in which ``socrates`` is no ``Human`` at all.

    The contract is :func:`nonempty_sort_axioms`' own. The atoms are background
    facts: a caller adds them as its OWN top-level, never-negated assumptions --
    premises for an entailment, extra asserted conjuncts for a satisfiability
    question -- next to whatever it decides, and computes them over the premises
    AND the conclusion. They are never folded into the per-formula translation,
    which is polarity-blind: conjoined onto a conclusion, ``S(c)`` would become
    something to prove. (``to_fol(..., include_sort_facts=True)`` does conjoin
    them, and is therefore right only for a sentence that is itself asserted.)

    One atom per distinct ``(constant, sort)`` pair, in first-occurrence order;
    an empty tuple when there is no sorted constant. The atom is built over the
    name AS WRITTEN IN ``sentences``. A writer that renames a constant on its
    way out (the TPTP, Prover9 and SMT-LIB writers do) must therefore take the
    atoms from the formulas it actually writes, or the fact would be about
    another symbol than the one its premises mention. A modal route, whose sort
    guard carries a world argument, lifts the atom itself.
    """
    pairs: List[Tuple[str, str]] = []
    for s in sentences:
        for node in s.walk():
            if isinstance(node, SortedConstant) and (node.sort, node.name) not in pairs:
                pairs.append((node.sort, node.name))
    return tuple(Atom(sort, (Constant(name),)) for sort, name in pairs)


def sort_axioms(*sentences: Node, avoid_names=()) -> Tuple[Node, ...]:
    """Everything the guard reading of ``sentences`` needs as background:
    :func:`nonempty_sort_axioms` followed by :func:`sort_membership_axioms`.
    ``avoid_names`` is :func:`nonempty_sort_axioms`' own.

    This is the premise list to hand to a decision procedure together with the
    :func:`to_fol` images (or with the sorted sentences themselves, whose
    ``to_z3`` / ``to_tptp`` / ``to_prover9`` reduce on their own)::

        api.prove(to_fol(goal), [to_fol(p) for p in premises] + list(sort_axioms(*premises, goal)))

    ``api.prove`` and the backends add it themselves for sorted input.
    :func:`subsort_axioms` is the third family, for a
    :class:`~unicode_logic_kit.fol.signature.Signature` that declares subsorts.
    """
    return nonempty_sort_axioms(*sentences, avoid_names=avoid_names) + sort_membership_axioms(*sentences)


def lower_counting(node: Node, avoid_names=None) -> Node:
    """Replace every counting quantifier of ``node``, plain and sorted, by its expansion.

    ``∃≥n x φ`` becomes the distinct-witnesses formula of :meth:`Count._expand`, and a
    sorted ``∃≥n x:S φ`` the same over the guarded matrix ``S(x) ∧ φ`` (what
    :meth:`SortedCount._relativize` makes of it). Nothing else changes: the other sorted
    nodes stay, so a caller that goes on to translate or rename the result sees them.

    This is the step to take BEFORE a problem's symbols are renamed for a text with one
    namespace (the SMT-LIB writers): the witnesses are minted here, so they are names of
    the problem like any other and the renaming keeps every symbol of every kind apart.
    ``avoid_names`` is the set of every name of the whole problem (see
    :func:`~unicode_logic_kit.fol._identifiers.symbol_names`); the witnesses are fresh
    against it and are added to it, so that the expansions of one problem mint distinct
    names. ``None`` avoids only the names of ``node`` itself. A predicate quantifier that
    has the name of a sort in its scope is renamed, as :func:`to_fol` does, so that it does
    not bind the guard.

    Raises:
        NotImplementedError: a bound beyond what :meth:`Count._expand` materialises.
    """
    return _lower_counting(_keep_sort_guards_free(node), avoid_names)


def _lower_counting(node: Node, avoid_names) -> Node:
    """The recursion of :func:`lower_counting`."""
    node = node.map_children(lambda child: _lower_counting(child, avoid_names))
    if isinstance(node, SortedCount):
        node = Count(node.op, node.n, node.variable,
                     And(Atom(node.sort, (node.variable,)), node.formula))
    if isinstance(node, Count):
        return node._expand(avoid_names)
    return node
