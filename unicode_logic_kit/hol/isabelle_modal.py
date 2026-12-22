r"""Isabelle/HOL shallow semantical embedding (SSE) of quantified modal logic.

This module *emits* a complete, loadable Isabelle/HOL theory (``theory NAME
imports Main begin ... end``) that shallow-embeds a modal formula in the
Benzmüller style and states it as a **real** ``lemma`` (not a comment). It is the
faithful Isabelle counterpart of the THF export
:func:`unicode_logic_kit.fol.qml.to_thf_modal` and is kept consistent with the
ground-truth Kripke evaluator
:func:`unicode_logic_kit.semantics.kripke.satisfies_modal`.

What it covers
--------------
The full modal family handled by the AST:

- **alethic** ``Box`` □ / ``Diamond`` ◇ over an accessibility relation ``r``;
- **epistemic** ``Knows`` and **doxastic** ``Believes`` over **agent-indexed**
  relations ``rk`` / ``rb`` of type ``'a \<Rightarrow> i \<Rightarrow> i \<Rightarrow> bool`` — the
  agent is a first-class *term* (``Variable`` or ``Constant``), so a bound object
  variable in agent position (``∀x (Student(x) → K_x φ)``) quantifies over agents,
  exactly as in :func:`satisfies_modal`;
- **deontic** ``Obligatory`` / ``Permitted`` over a (serial) relation ``d``;
- **temporal** ``Always`` / ``Eventually`` over the henceforth relation ``t`` and
  ``Next`` over the one-step relation ``n``, plus the binary interval operators
  ``Until`` / ``Since`` as inductive least fixpoints over ``n`` (see below).

The embedding is **faithful to** :func:`satisfies_modal` on the overlapping
fragment: every modality is read as a box/diamond over the corresponding
relation and object quantifiers are ``existsAt``-guarded (actualist).

Identity is **rigid** (see "Equality" below), matching
:func:`unicode_logic_kit.fol.qml.qml_is_valid`.

Equality
--------
An identity atom ``t₁ = t₂`` is Isabelle's own polymorphic ``=`` over the entity
type ``e``, lifted with a world binder that is never used —
``(\<lambda>_. t₁ = t₂)`` — so it takes **no world argument** and cannot vary by
world. ``t₁ ≠ t₂`` is lowered to ``¬(t₁ = t₂)`` first, exactly as
:func:`unicode_logic_kit.fol.qml.qml_translate` does (the lowering is
:func:`unicode_logic_kit.fol.qml._st_equality` itself, imported rather than
copied). Consequences, each one a theorem of the emitted theory and the same
verdict ``qml_is_valid`` gives: ``a = a``, ``a = b → b = a``, transitivity, the
necessity of identity ``a = b → □(a = b)`` and of distinctness
``a ≠ b → □(a ≠ b)`` (valid in every frame, under every ``mode``),
``◇(a = b) → a = b``, and Leibniz's law ``a = b → (P(a) ↔ P(b))`` /
``a = b → (□P(a) ↔ □P(b))`` and congruence over function symbols.
``□(a = b) → a = b`` is **not** valid in ``K`` (a dead-end world makes the box
vacuously true) and is valid exactly when the frame guarantees a
successor-or-self (``T``, ``S4``, ``S5``, ``KD``, ``KD45``).

Identity ranges over the whole entity type ``e`` and is **not** existence-guarded
under a varying domain (``qml``'s documented choice): ``a = a`` holds at a world
where ``a`` does not exist, and ``∃x (x = c)`` — which *does* go through the
``existsAt``-guarded ``mexists`` — is valid under ``constant`` / ``possibilist``
and not under the actualist modes. The ordering atoms ``<`` ``>`` ``≤`` ``≥`` are
still ordinary uninterpreted world-relativized predicates (``flt`` …), as in
``qml``. An ``=`` / ``≠`` atom that is not binary raises ``ValueError``, again as
in ``qml``.

Temporal caveat (henceforth / transitive closure)
-------------------------------------------------
``satisfies_modal`` reads ``Always``/``Eventually`` over the **reflexive-transitive
closure** of the one-step ``"temporal"`` relation, whereas a plain shallow
abbreviation can only quantify over the relation it is given. This module emits
the **box/diamond-over-``t`` reading** and, when ``temporal_closure=True`` (the
default), additionally constrains ``t`` to be a *reflexive + transitive* relation
via frame axioms, so ``t`` denotes the henceforth relation directly and the
embedding matches the closure semantics. ``Next`` is the genuine one-step box over
the one-step successor relation ``n``. In ``satisfies_modal`` ``Always`` /
``Eventually`` close over the **same** one-step ``"temporal"`` relation that
``Next`` reads, so every one-step successor is henceforth-reachable and
``Always(P) → Next(P)`` is valid. To keep the embedding faithful, when ``Next``
co-occurs with ``Always`` / ``Eventually`` (both ``n`` and ``t`` declared) this
module emits the linking axiom ``n_in_t : "⋀w v. n w v ⟹ t w v"`` (one-step
successor ⟹ henceforth-reachable), so ``Always(P) → Next(P)`` is likewise a
theorem of the emitted theory.

Binary interval operators ``Until`` / ``Since``
-----------------------------------------------
``Until`` and ``Since`` are emitted as **inductive least-fixpoint predicates**
``muntil`` / ``msince`` over the one-step relation ``n`` (not as box/diamond
abbreviations). ``muntil phi psi`` is the least predicate closed under
``psi w ⟹ muntil w`` and ``phi w ∧ n w v ∧ muntil v ⟹ muntil w``, so it denotes
exactly the **finite forward ``n``-paths** with ``psi`` at the endpoint and
``phi`` at every earlier point — the faithful counterpart of the depth-first path
search in :func:`satisfies_modal` (``_until_holds``); ``msince`` is the backward
mirror over the converse of ``n`` (``_since_holds``). A plain interval reading over
the closure ``t`` would *not* be faithful on branching / short-cut frames (it asks
``phi`` at every ``t``-intermediate world, the path search only along one path); the
least fixpoint is faithful on **every** frame. Because these read the one-step
relation ``n``, using ``Until`` / ``Since`` declares ``n`` (as ``Next`` does) and,
when ``Always`` / ``Eventually`` also occur, links ``n`` into the henceforth ``t``
so the two agree. The Isabelle-verified characterization (the strong-Until /
Since fixpoint equation and reachability) lives in ``tests/test_hol_isabelle_modal``
and the live ``check_theory`` gate.

Cross-family bridges (``bridges=``)
-----------------------------------
``frame=`` and ``systems=`` each constrain exactly **one** relation. A *bridge*
relates **two** relations belonging to different modal families, which is why it
is a separate, **opt-in** option and not another ``systems=`` entry. Three are
available (see :data:`BRIDGES`):

======================================  ====================  ==========================
name                                    schema                exact frame correspondent
======================================  ====================  ==========================
``knowledge_implies_belief``            ``K_a φ → B_a φ``     ``rb ⊆ rk``
``sincerity``                           ``Say_a φ → B_a φ``   ``rb ⊆ rs``
``ought_implies_can``                   ``Oφ → ◇φ``           ``∀w. ∃v. d w v ∧ r w v``
======================================  ====================  ==========================

Each condition is the **exact** correspondent of its schema — necessary as well
as sufficient — established by brute force over every frame on ≤ 2 worlds against
:func:`satisfies_modal`, not quoted from the literature. In particular
``ought_implies_can`` is deliberately **not** the frequently quoted inclusion
``d ⊆ r``: measured, ``d ⊆ r`` alone does not validate ``Oφ → ◇φ`` at all (a world
with no ``d``-successor makes ``Oφ`` vacuously true while ``◇φ`` is false), and
``d ⊆ r`` *together with* ``d``-seriality validates the strictly stronger
``□φ → Oφ`` ("whatever is necessary is obligatory") that the caller never asked
for. The emitted "meet" condition subsumes ``d``-seriality and does *not*
validate ``□φ → Oφ``. ``d_serial`` is still emitted alongside it — redundant but
harmless, and dropping it would change :func:`modal_axiom_names`' documented
output.

Bridges are OFF by default. A bridge whose partner family does not occur in the
formula **raises** ``ValueError``: silently skipping it would emit a weaker logic
than requested, and declaring the missing relation anyway is not conservative
(``d_meets_r`` entails seriality of the alethic ``r``, measurably turning
``□P → ◇P`` from invalid into valid under ``frame='K'``). See
:func:`_bridge_axioms` for the full argument.

Honesty
-------
The toolkit *emits* a theory; it does **not** run Isabelle, Sledgehammer, or any
prover. First-order modal logic, like FOL, is **undecidable but semi-decidable**
(validity is recursively enumerable; full second-order logic is *not even
semi-decidable*), so a successful emission means "here is a sound problem an
external prover *may* discharge", never "the formula is decided". Propositional
modal K/T/S4/S5 *are* decidable, but this emitter does not itself decide them.
The default proof tactic is a Sledgehammer hook followed by an ``oops`` fallback
so the emitted theory always loads even when no automatic proof is found.

Public API
----------
:func:`to_isabelle_modal` (the real ``to_isabelle_modal`` replacement),
:func:`isabelle_modal_theory` (alias with an explicit ``theory_name``),
and the constants :data:`ISABELLE_TACTICS` and :data:`BRIDGES`.
"""

import re
from typing import Dict, Iterable, List, Optional, Sequence, Tuple, TypedDict

from unicode_logic_kit.fol.nodes import (
    Node, Variable, Constant, Number, Function,
    Atom, Not, And, Or, Xor, Implies, Iff, Quantifier, Contrast,
    Box, Diamond, Knows, Believes, Says, Wants,
    Always, Eventually, Next, Until, Since,
    Historically, Once, Previous, Nominal, At,
    Obligatory, Permitted, SortedQuantifier,
)
from unicode_logic_kit.fol._fol_nodes import constant_name_to_ascii
from unicode_logic_kit.fol._msfl_nodes import (
    _reduce_nl_nodes, nonempty_sort_axioms, sort_membership_axioms,
)
from unicode_logic_kit.fol._numeral_symbols import numerals_as_constants, prefixed_numeral_name
from unicode_logic_kit.fol._symbol_names import SymbolNames, dedupe
from unicode_logic_kit.hol._isabelle_words import ISABELLE_WORDS
from unicode_logic_kit.fol._truth_constants import truth_value
# Down (the ↓ binder, N1) is not yet re-exported through fol.nodes / fol's
# public __init__ / the top-level unicode_logic_kit package (that three-file
# edit is outside this change's file ownership — see the change's own
# report); imported directly from its defining module in the meantime, the
# same class object either import path would give.
from unicode_logic_kit.fol._hybrid_nodes import Down
from unicode_logic_kit.fol.frames import FRAMES as _SHARED_FRAMES
# Identity is RIGID here exactly as in the first-order embedding: the lowering rule
# (``t1 != t2`` -> ``not (t1 = t2)``, binary-only) is qml's own, imported rather than
# copied so the two routes cannot drift apart on what counts as an identity atom.
from unicode_logic_kit.fol.qml import _st_equality, _EQUALITY_PREDICATES

# --------------------------------------------------------------------------- #
# Configuration tables (kept in sync with qml.py / satisfies_modal).
# --------------------------------------------------------------------------- #

# Frame systems for the ALETHIC relation r — the shared registry
# (unicode_logic_kit.fol.frames), so this route understands the same systems as
# every other one. Being higher-order, it is the route that CAN carry the
# three conditions with no first-order frame condition (Löb, McKinsey, Grz):
# it asserts the schema itself, with the proposition universally generalised.
_FRAMES = _SHARED_FRAMES


_ACTUALIST_MODES = frozenset({"varying", "increasing", "cumulative", "decreasing"})
_CONSTANT_MODES = frozenset({"constant", "possibilist"})

_FORALL = ("∀", "forall")
_EXISTS = ("∃", "exists")

# Available proof-tactic presets for the emitted lemma. Each maps to the Isabelle
# proof text placed after the lemma statement. ``sledgehammer`` is the honest
# default: it inserts a Sledgehammer invitation and an ``oops`` so the theory
# always loads (Isabelle treats ``oops`` as "abandon this goal" — syntactically
# valid, nothing claimed proved).
#: Proof-tactic presets for the emitted lemma, keyed by name; the value is the
#: Isabelle proof text placed after the lemma statement. ``"sledgehammer"`` is
#: the honest default — see the comment above for why a theory that always
#: loads matters more here than one that claims a proof.
ISABELLE_TACTICS = {
    "sledgehammer": "  sledgehammer\n  oops",
    "auto": "  by auto",
    "blast": "  by blast",
    "metis": "  by (metis (full_types))",
    "smt": "  by (smt (verit))",
    "simp": "  by simp",
    "force": "  by force",
    "oops": "  oops",
    "sorry": "  sorry",
}

# Tactics whose ``by ...`` proof needs the frame / domain axioms brought into the
# proof context: a bare ``axiomatization where r_refl: ...`` fact is NOT in the
# default claset/simpset, so ``by blast`` / ``by auto`` / ``by (metis ...)`` cannot
# see it and any axiom-dependent validity (T/S4/S5/KD/KD45, temporal closure, a
# domain regime) fails to discharge even though the formula is valid and the theory
# sound. For these tactics we emit ``using <axioms> by <tactic>``. ``sledgehammer``
# finds its own facts; ``oops`` / ``sorry`` prove nothing, so they are excluded.
_BY_TACTICS = frozenset({"auto", "blast", "metis", "smt", "simp", "force"})

_AXIOM_NAME_RE = re.compile(r"axiomatization where (\w+):")


def _axiom_names(axiom_lines: List[str]) -> List[str]:
    """Read the fact names out of emitted ``axiomatization where NAME: ...`` lines."""
    out: List[str] = []
    for ln in axiom_lines:
        m = _AXIOM_NAME_RE.search(ln)
        if m:
            out.append(m.group(1))
    return out

# Names for the symbolic predicates that are STILL ordinary uninterpreted world-
# relativized predicates here (the orderings; same convention as fol.qml). ``=`` / ``≠``
# are NOT among the predicates this table names any more: identity is rigid, lowered by
# :func:`_lower_identity` to HOL's own ``=`` and never declared as a constant. The two
# entries are kept only so that, in a formula that contains identity, they keep claiming
# ``feq`` / ``fneq`` first (see :class:`_IsaNames`), as they do in the THF resolver --
# a user predicate literally spelled ``feq`` is then pushed to ``feq_2`` in both.
_PRED_ALIAS = {"=": "feq", "≠": "fneq", "<": "flt", ">": "fgt", "≤": "fle", "≥": "fge"}


# --------------------------------------------------------------------------- #
# Rigid identity.
# --------------------------------------------------------------------------- #

def _has_identity(formula: Node) -> bool:
    """Whether ``formula`` contains an ``=`` / ``≠`` atom (of ANY arity)."""
    return any(isinstance(n, Atom) and n.predicate in _EQUALITY_PREDICATES
               for n in formula.walk())


def _lower_identity(formula: Node, who: str) -> Node:
    """Lower every ``≠`` to ``¬(=)`` and refuse a non-binary identity atom.

    This is :func:`unicode_logic_kit.fol.qml._st_equality` applied to each ``=`` / ``≠``
    atom -- the very rule ``qml_translate`` uses, so the HOL routes and the
    first-order route read the same atoms the same way. ``who`` names the calling
    exporter in the error message (qml's own message names qml). A formula with no
    identity atom is returned UNCHANGED (the same object), so every equality-free
    formula is emitted byte-for-byte as before.
    """
    if not _has_identity(formula):
        return formula

    def lower(node: Node) -> Node:
        if isinstance(node, Atom) and node.predicate in _EQUALITY_PREDICATES:
            try:
                return _st_equality(node)
            except ValueError as exc:
                msg = str(exc)
                raise ValueError(who + ": " + (msg[5:] if msg.startswith("qml: ")
                                               else msg)) from None
        return node.map_children(lower)

    return lower(formula)


# --------------------------------------------------------------------------- #
# Name sanitising.
# --------------------------------------------------------------------------- #

# Built-in identifiers of the emitted theory — the world type, the accessibility
# relations / existence predicate, and every lifted-operator abbreviation. A user
# predicate / constant / function whose sanitised name lands here would shadow the
# embedding and break loadability, so _safe_name disambiguates it with a trailing "_".
# NOTE the axiom / bridge FACT names (r_refl, n_in_t, d_serial, rb_in_rk, ...) are
# deliberately absent: they live in Isabelle's fact namespace, not the consts
# namespace, so a user predicate sanitising onto one of them cannot shadow it.
_RESERVED = frozenset({
    "i", "e", "existsAt",
    "r", "rk", "rb", "rs", "rw", "d", "t", "n",
    "mnot", "mand", "mor", "mimp", "miff", "mvalid", "mbox", "mdia",
    "knows", "believes", "says", "wants", "obl", "perm",
    "malways", "meventually", "mnext",
    "mhistorically", "monce", "mprevious", "muntil", "msince",
    "mforall", "mexists",
})

#: The names of the lifted operators (the long entries of :data:`_RESERVED`): a binder spelled
#: like one would shadow the operator in its own scope, so no bound variable gets one of them.
_OPERATOR_NAMES = frozenset(name for name in _RESERVED if len(name) > 2)


def _safe_name(name: str) -> str:
    """Turn a predicate/constant/function name into a legal lowercase ASCII Isabelle id.

    Disambiguates names that would collide with a built-in embedding identifier
    (a relation, the existence predicate, the world type, or a lifted operator).

    Non-ASCII characters are transliterated FIRST via
    :func:`~unicode_logic_kit.fol._fol_nodes.constant_name_to_ascii` (ASCII passthrough;
    Greek -> conventional name; anything else -> a reversible ``uXXXX`` escape) — an
    Isabelle ``consts`` identifier is ASCII-only, so a raw Unicode letter reaching this
    far (``str.isalnum()`` is ``True`` for almost every one of them, so the old
    alnum-or-underscore filter alone let them straight through) would be silent
    corruption of the loaded theory, not sanitisation. ``constant_name_to_ascii`` is
    the identity on an already-ASCII string, so this changes nothing for a name that
    was already legal — the digit-lead (``c_`` prefix) and reserved-word handling below
    are exactly what they were before.
    """
    if name in _PRED_ALIAS:
        return _PRED_ALIAS[name]
    out = "".join(c if (c.isalnum() or c == "_") else "_"
                   for c in constant_name_to_ascii(str(name)))
    if not out:
        out = "p"
    if not (out[0].isalpha() or out[0] == "_"):
        out = "c_" + out
    # Lower-case the leading char so it cannot collide with a bound type/var.
    out = out[0].lower() + out[1:]
    while out in _RESERVED:
        out = out + "_"
    return out


def _var_name(name: str) -> str:
    """Isabelle term-variable name (object variables stay lowercase, legal).

    Same ASCII-transliteration fix as :func:`_safe_name`, for the same reason: a raw
    non-ASCII variable name previously reached the Isabelle text verbatim (only
    non-alnum/underscore ASCII punctuation was replaced), which is not a legal
    Isabelle identifier. Use :meth:`_IsaNames.variable` for a per-formula unique
    token — ``_var_name`` alone can map two distinct source names onto the same
    token once they are both transliterated (the same class of gap ``_safe_name``
    has, closed there by :class:`_IsaNames`'s ``dedupe``-backed maps).
    """
    out = "".join(c if (c.isalnum() or c == "_") else "_"
                   for c in constant_name_to_ascii(str(name)))
    if not out or not (out[0].isalpha() or out[0] == "_"):
        out = "x_" + out
    return out


class _IsaNames(SymbolNames):
    """Per-formula Isabelle constant-name resolver (the shared :class:`SymbolNames` over
    ``_safe_name`` + the equality aliases), so distinct source symbols that sanitise
    alike (``Ab`` / ``ab``) — or a predicate used at two arities — get DISTINCT
    ``consts``. Without it ``□Ab → □ab`` could collapse to a tautology and emit duplicate
    ``consts`` (which Isabelle rejects).
    """

    def __init__(self, formula: Node, reserved=frozenset()):
        # ``reserved`` holds the free variables of the axioms of this theory
        # (:func:`_axiom_variable_names`): a symbol of the user never has one of those
        # spellings, it gets a numbered variant instead. Nor does it have the spelling of a
        # word of Isabelle's syntax (:data:`ISABELLE_WORDS`: ``open``, ``o``, ``ML_file``),
        # which is no name at all in the theory.
        super().__init__(formula, _safe_name, _PRED_ALIAS,
                         reserved=frozenset(reserved) | ISABELLE_WORDS)
        # Identity is rigid HOL ``=`` (see _atom), not a predicate: it gets no
        # ``consts`` line and no entry here. (SymbolNames collected it with every other
        # atom, and let it claim ``feq`` / ``fneq`` -- which only matters to a user
        # predicate literally spelled that way, pushed to ``feq_2``: still unique.)
        for key in [k for k in self.pred if k[0] in _EQUALITY_PREDICATES]:
            del self.pred[key]
        # Nominals become world constants ``nom_<name> :: i`` — the same reserved
        # ``nom_`` prefix the standard translation uses, deduped against every
        # other emitted constant. _safe_name may append "_" to dodge reserved
        # single letters (e.g. the world type "i"), but Isabelle REJECTS
        # identifiers with a trailing underscore — the "nom_" prefix already
        # dodges those names, so strip it; dedupe with digit suffixes (legal).
        taken = (set(self.pred.values()) | set(self.const.values())
                 | set(self.func.values()))
        self.nom: Dict[str, str] = {}
        for n in formula.walk():
            if isinstance(n, Nominal) and n.name not in self.nom:
                cand = "nom_" + (_safe_name(n.name).rstrip("_") or "x")
                while cand in taken:
                    cand += "0"
                taken.add(cand)
                self.nom[n.name] = cand
        self._var_map: Dict[str, str] = {}
        # A binder shadows every constant of its own name inside its scope, so a bound
        # variable never has the spelling of a constant, predicate, function or nominal
        # constant of the theory, nor of a lifted operator, nor of a word of the syntax.
        self._var_used: set = taken | _OPERATOR_NAMES | ISABELLE_WORDS

    def nominal(self, name: str) -> str:
        """The world constant naming nominal ``name``."""
        return self.nom[name]

    def variable(self, name: str) -> str:
        """Unique Isabelle bound-variable token for object-variable ``name``.

        Isabelle variables are not case-folded the way THF's are, so the pre-existing
        `x`/`X` case collision THF's variable resolver preserves does not arise here.
        What DOES need de-collision is the same ASCII-transliteration gap
        :func:`_var_name` closed for individual names: two distinct source names could
        still coincide AFTER transliteration (e.g. a literal ``theta`` and the Greek
        ``θ``, both -> ``theta``). Routed through
        :func:`~unicode_logic_kit.fol._symbol_names.dedupe` against a token pool of this
        resolver instance that STARTS with every token of the theory's own constants,
        predicates, functions and nominal constants and with the names of the lifted
        operators. That is not optional: a binder shadows a constant of its own name
        inside its scope, so ``∀x P(x, c)`` with a constant spelled ``x`` would be written
        ``(\\<lambda>x. (p x x))`` -- the constant captured, a different sentence. A variable
        whose natural token is taken gets a numbered variant (``x_2``).
        """
        if name in self._var_map:
            return self._var_map[name]
        cand = dedupe(_var_name(name), self._var_used)
        self._var_map[name] = cand
        return cand


# --------------------------------------------------------------------------- #
# Term rendering.
# --------------------------------------------------------------------------- #

def _term(node: Node, names: "_IsaNames") -> str:
    """Render an individual term (used as an argument to a lifted predicate)."""
    if isinstance(node, Variable):
        return names.variable(node.name)
    if isinstance(node, Constant):
        return names.constant(node.name)
    if isinstance(node, Number):
        return names.constant(prefixed_numeral_name(node.value))
    if isinstance(node, Function):
        head = names.function(node)
        if not node.args:
            return head
        return "(" + head + " " + " ".join(_term(a, names) for a in node.args) + ")"
    raise NotImplementedError(
        f"to_isabelle_modal: unsupported term {type(node).__name__}.")


# --------------------------------------------------------------------------- #
# Formula lifting:  Node  ->  Isabelle term of type  i => bool.
# --------------------------------------------------------------------------- #

def _atom(node: Atom, names: "_IsaNames") -> str:
    r"""Lift an atom to ``(pred a1 ... an)`` — a value of type ``i => bool``.

    An identity atom (``=``; ``≠`` was lowered to ``¬(=)`` by :func:`_lower_identity`
    before any atom is lifted) is HOL's own ``=`` over the entity terms, under a
    world binder it never uses: ``(\<lambda>_. a = b)``. No world argument means it
    cannot vary by world (rigid identity, qml's reading), and the binder is the
    anonymous ``_`` rather than a name so a user variable called ``w`` can never be
    captured by it.
    """
    constant = truth_value(node)
    if constant is not None:
        # `$true` / `$false`: HOL's own True / False under the anonymous world binder,
        # so they cannot vary by world.
        return "(\\<lambda>_. True)" if constant else "(\\<lambda>_. False)"
    if node.predicate == "=":
        left, right = node.args
        return f"(\\<lambda>_. {_term(left, names)} = {_term(right, names)})"
    head = names.atom(node)
    if not node.args:
        return head
    return "(" + head + " " + " ".join(_term(a, names) for a in node.args) + ")"


def _lift(node: Node, names: "_IsaNames") -> str:
    r"""Lift a modal formula to an Isabelle term of type ``i \<Rightarrow> bool``.

    Mirrors the THF ``_thf_lift`` and stays faithful to ``satisfies_modal``: every
    modality becomes a box/diamond over the matching relation, object quantifiers
    are existsAt-guarded, and the agent of Knows/Believes is carried as a real term.
    """
    if isinstance(node, Atom):
        return _atom(node, names)
    if isinstance(node, Not):
        return f"(mnot {_lift(node.formula, names)})"
    if isinstance(node, And):
        return f"(mand {_lift(node.left, names)} {_lift(node.right, names)})"
    if isinstance(node, Or):
        return f"(mor {_lift(node.left, names)} {_lift(node.right, names)})"
    if isinstance(node, Xor):
        # Xor ≡ ¬(φ ↔ ψ); satisfies_modal reads Xor as truth-value inequality.
        return f"(mnot (miff {_lift(node.left, names)} {_lift(node.right, names)}))"
    if isinstance(node, Implies):
        return f"(mimp {_lift(node.left, names)} {_lift(node.right, names)})"
    if isinstance(node, Iff):
        return f"(miff {_lift(node.left, names)} {_lift(node.right, names)})"

    if isinstance(node, Box):
        return f"(mbox {_lift(node.formula, names)})"
    if isinstance(node, Diamond):
        return f"(mdia {_lift(node.formula, names)})"

    if isinstance(node, Contrast):
        # Truth-functionally conjunction (Contrast's own contract).
        return f"(mand {_lift(node.left, names)} {_lift(node.right, names)})"
    if isinstance(node, Knows):
        return f"(knows {_term(node.agent, names)} {_lift(node.formula, names)})"
    if isinstance(node, Believes):
        return f"(believes {_term(node.agent, names)} {_lift(node.formula, names)})"
    if isinstance(node, Says):
        return f"(says {_term(node.agent, names)} {_lift(node.formula, names)})"
    if isinstance(node, Wants):
        return f"(wants {_term(node.agent, names)} {_lift(node.formula, names)})"

    if isinstance(node, Obligatory):
        return f"(obl {_lift(node.formula, names)})"
    if isinstance(node, Permitted):
        return f"(perm {_lift(node.formula, names)})"

    if isinstance(node, Always):
        return f"(malways {_lift(node.formula, names)})"
    if isinstance(node, Eventually):
        return f"(meventually {_lift(node.formula, names)})"
    if isinstance(node, Next):
        return f"(mnext {_lift(node.formula, names)})"
    if isinstance(node, Historically):
        # "now and at every past point": box over the CONVERSE of the henceforth
        # closure t — matching satisfies_modal's converse-relation reading.
        return f"(mhistorically {_lift(node.formula, names)})"
    if isinstance(node, Once):
        # "now or at some past point": diamond over the converse of t.
        return f"(monce {_lift(node.formula, names)})"
    if isinstance(node, Previous):
        # "at every immediate past point": box over the converse of one-step n.
        return f"(mprevious {_lift(node.formula, names)})"

    if isinstance(node, Nominal):
        # A nominal is true at exactly the world it names: the world constant
        # nom_<name>, mirroring standard_translation's reserved nom_ prefix and
        # KripkeModel's nominals= assignment.
        return f"(\\<lambda>w. w = {names.nominal(node.name)})"
    if isinstance(node, At):
        # @i φ: evaluate φ AT the named world, regardless of the current one. The world
        # binder is anonymous: it is not used, and a named one would capture an object
        # variable of the body spelled ``w`` (``∀w @i P(w)``).
        return (f"(\\<lambda>_. {_lift(node.formula, names)} "
                f"{names.nominal(node.nominal.name)})")
    if isinstance(node, Down):
        raise NotImplementedError(
            "to_isabelle_modal: the ↓ binder is not supported by this HOL "
            "embedding — H(@,↓) validity is undecidable, and this emitter's "
            "job (a lemma statement for Sledgehammer/a tactic) assumes a goal "
            "shape a human or ATP proof search can be expected to close, not "
            "an open research question. Use "
            "unicode_logic_kit.fol.modal_translation.down_is_valid (Z3, "
            "PROVED-only) or unicode_logic_kit.atp.kripke_enum.KripkeEnumBackend "
            "/ modal_enum_search (bounded search, REFUTED-only) instead.")

    if isinstance(node, Quantifier):
        x = names.variable(node.variable.name)
        binder = "mforall" if node.type in _FORALL else "mexists"
        return f"({binder} (\\<lambda>{x}. {_lift(node.formula, names)}))"

    if isinstance(node, Until):
        # Strong "left until right" as the inductive predicate ``muntil`` (least
        # fixpoint over the one-step relation n), matching satisfies_modal's finite
        # forward-path search exactly. See _until_block.
        return f"(muntil {_lift(node.left, names)} {_lift(node.right, names)})"
    if isinstance(node, Since):
        # Past-tense "left since right" as ``msince`` (least fixpoint over the CONVERSE
        # of n), the backward mirror of muntil — matching satisfies_modal's backward
        # path search. See _since_block.
        return f"(msince {_lift(node.left, names)} {_lift(node.right, names)})"
    if isinstance(node, SortedQuantifier):
        raise NotImplementedError(
            "to_isabelle_modal: SortedQuantifier is not supported; use a plain ∀x/∃x.")
    if type(node).__name__ in ("Would", "Might"):
        raise NotImplementedError(
            "to_isabelle_modal: the counterfactuals □→/◇→ read a similarity "
            "ordering (Lewis spheres), not an accessibility relation — use "
            "hol.isabelle_conditional / isabelle_decide_counterfactual.")
    raise NotImplementedError(
        f"to_isabelle_modal: unsupported node type {type(node).__name__}.")


# --------------------------------------------------------------------------- #
# Signature discovery (which operators / relations / typed consts are needed).
# --------------------------------------------------------------------------- #

class _Sig:
    """Collected signature: predicates, constants, functions, and used modalities."""

    def __init__(self):
        self.preds = {}     # safe_name -> arity (object args)
        self.consts = set()  # safe_name
        self.funcs = {}     # safe_name -> arity
        self.uses_alethic = False
        self.uses_epistemic = False
        self.uses_doxastic = False
        self.uses_assertive = False  # Says  (agent-indexed relation rs, plain K)
        self.uses_bouletic = False   # Wants (agent-indexed relation rw, plain K)
        self.uses_deontic = False
        self.uses_temporal = False   # Always / Eventually / Historically / Once (t)
        self.uses_past = False       # Historically / Once (converse-of-t readers)
        self.uses_next = False       # Next                 (relation n)
        self.uses_previous = False   # Previous (converse-of-n reader)
        self.uses_until = False      # Until (inductive muntil over n)
        self.uses_since = False      # Since (inductive msince over converse n)
        self.uses_hybrid = False     # Nominal / At (world constants nom_*)
        self.has_quant = False

    @property
    def needs_next_rel(self) -> bool:
        """Whether the one-step relation ``n`` must be declared.

        ``n`` is needed by ``Next`` (mnext), ``Previous`` (mprevious — its
        converse), and the inductive ``muntil`` / ``msince`` (one-step forward /
        backward path search).
        """
        return (self.uses_next or self.uses_previous
                or self.uses_until or self.uses_since)


def _scan_term(node: Node, sig: _Sig) -> None:
    if isinstance(node, Constant):
        sig.consts.add(_safe_name(node.name))
    elif isinstance(node, Number):
        sig.consts.add(_safe_name(prefixed_numeral_name(node.value)))
    elif isinstance(node, Function):
        sig.funcs[_safe_name(node.name)] = len(node.args)
        for a in node.args:
            _scan_term(a, sig)
    # Variables contribute nothing to the signature.


def _scan(node: Node, sig: _Sig) -> None:
    """Walk the formula collecting the signature and which modalities are used."""
    if isinstance(node, Atom):
        if node.predicate not in _EQUALITY_PREDICATES and truth_value(node) is None:
            sig.preds[_safe_name(node.predicate)] = len(node.args)
        for a in node.args:
            _scan_term(a, sig)
        return
    if isinstance(node, (Not,)):
        _scan(node.formula, sig)
        return
    if isinstance(node, (And, Or, Xor, Implies, Iff, Contrast)):
        _scan(node.left, sig)
        _scan(node.right, sig)
        return
    if isinstance(node, Box):
        sig.uses_alethic = True
        _scan(node.formula, sig)
        return
    if isinstance(node, Diamond):
        sig.uses_alethic = True
        _scan(node.formula, sig)
        return
    if isinstance(node, Knows):
        sig.uses_epistemic = True
        _scan_term(node.agent, sig)
        _scan(node.formula, sig)
        return
    if isinstance(node, Believes):
        sig.uses_doxastic = True
        _scan_term(node.agent, sig)
        _scan(node.formula, sig)
        return
    if isinstance(node, Says):
        sig.uses_assertive = True
        _scan_term(node.agent, sig)
        _scan(node.formula, sig)
        return
    if isinstance(node, Wants):
        sig.uses_bouletic = True
        _scan_term(node.agent, sig)
        _scan(node.formula, sig)
        return
    if isinstance(node, (Obligatory, Permitted)):
        sig.uses_deontic = True
        _scan(node.formula, sig)
        return
    if isinstance(node, (Always, Eventually)):
        sig.uses_temporal = True
        _scan(node.formula, sig)
        return
    if isinstance(node, (Historically, Once)):
        # Past closure operators read the CONVERSE of the same henceforth t.
        sig.uses_temporal = True
        sig.uses_past = True
        _scan(node.formula, sig)
        return
    if isinstance(node, Next):
        sig.uses_next = True
        _scan(node.formula, sig)
        return
    if isinstance(node, Previous):
        sig.uses_previous = True
        _scan(node.formula, sig)
        return
    if isinstance(node, Nominal):
        sig.uses_hybrid = True
        return
    if isinstance(node, At):
        sig.uses_hybrid = True
        _scan(node.formula, sig)
        return
    if isinstance(node, Down):
        raise NotImplementedError(
            "to_isabelle_modal: the ↓ binder is not supported by this HOL "
            "embedding — H(@,↓) validity is undecidable, and this emitter's "
            "job (a lemma statement for Sledgehammer/a tactic) assumes a goal "
            "shape a human or ATP proof search can be expected to close, not "
            "an open research question. Use "
            "unicode_logic_kit.fol.modal_translation.down_is_valid (Z3, "
            "PROVED-only) or unicode_logic_kit.atp.kripke_enum.KripkeEnumBackend "
            "/ modal_enum_search (bounded search, REFUTED-only) instead.")
    if isinstance(node, Quantifier):
        sig.has_quant = True
        _scan(node.formula, sig)
        return
    if isinstance(node, Until):
        sig.uses_until = True
        _scan(node.left, sig)
        _scan(node.right, sig)
        return
    if isinstance(node, Since):
        sig.uses_since = True
        _scan(node.left, sig)
        _scan(node.right, sig)
        return
    if isinstance(node, SortedQuantifier):
        raise NotImplementedError(
            "to_isabelle_modal: SortedQuantifier is not supported; use a plain ∀x/∃x.")
    if type(node).__name__ in ("Would", "Might"):
        raise NotImplementedError(
            "to_isabelle_modal: the counterfactuals □→/◇→ read a similarity "
            "ordering (Lewis spheres), not an accessibility relation — use "
            "hol.isabelle_conditional / isabelle_decide_counterfactual.")
    raise NotImplementedError(
        f"to_isabelle_modal: unsupported node type {type(node).__name__}.")


# --------------------------------------------------------------------------- #
# Fixed building blocks of the theory.
# --------------------------------------------------------------------------- #

# World type and the propositional/connective abbreviations are ALWAYS emitted.
_CORE_ABBREVS = [
    'abbreviation mnot :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
    '  "mnot \\<phi> \\<equiv> \\<lambda>w. \\<not> \\<phi> w"',
    'abbreviation mand :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
    '  "mand \\<phi> \\<psi> \\<equiv> \\<lambda>w. \\<phi> w \\<and> \\<psi> w"',
    'abbreviation mor :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
    '  "mor \\<phi> \\<psi> \\<equiv> \\<lambda>w. \\<phi> w \\<or> \\<psi> w"',
    'abbreviation mimp :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
    '  "mimp \\<phi> \\<psi> \\<equiv> \\<lambda>w. \\<phi> w \\<longrightarrow> \\<psi> w"',
    'abbreviation miff :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
    '  "miff \\<phi> \\<psi> \\<equiv> \\<lambda>w. \\<phi> w \\<longleftrightarrow> \\<psi> w"',
]

# validity: truth at every world.
_VALID_ABBREV = [
    'abbreviation mvalid :: "(i \\<Rightarrow> bool) \\<Rightarrow> bool" ("\\<lfloor>_\\<rfloor>") where',
    '  "\\<lfloor>\\<phi>\\<rfloor> \\<equiv> \\<forall>w. \\<phi> w"',
]


def _alethic_block() -> List[str]:
    return [
        'consts r :: "i \\<Rightarrow> i \\<Rightarrow> bool"  \\<comment> \\<open>alethic accessibility\\<close>',
        'abbreviation mbox :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "mbox \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. r w v \\<longrightarrow> \\<phi> v"',
        'abbreviation mdia :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "mdia \\<phi> \\<equiv> \\<lambda>w. \\<exists>v. r w v \\<and> \\<phi> v"',
    ]


def _epistemic_block() -> List[str]:
    return [
        'consts rk :: "e \\<Rightarrow> i \\<Rightarrow> i \\<Rightarrow> bool"  \\<comment> \\<open>agent-indexed epistemic accessibility\\<close>',
        'abbreviation knows :: "e \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "knows a \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. rk a w v \\<longrightarrow> \\<phi> v"',
    ]


def _doxastic_block() -> List[str]:
    return [
        'consts rb :: "e \\<Rightarrow> i \\<Rightarrow> i \\<Rightarrow> bool"  \\<comment> \\<open>agent-indexed doxastic accessibility\\<close>',
        'abbreviation believes :: "e \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "believes a \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. rb a w v \\<longrightarrow> \\<phi> v"',
    ]


def _assertive_block() -> List[str]:
    return [
        'consts rs :: "e \\<Rightarrow> i \\<Rightarrow> i \\<Rightarrow> bool"  \\<comment> \\<open>agent-indexed assertive accessibility (Says)\\<close>',
        'abbreviation says :: "e \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "says a \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. rs a w v \\<longrightarrow> \\<phi> v"',
    ]


def _bouletic_block() -> List[str]:
    return [
        'consts rw :: "e \\<Rightarrow> i \\<Rightarrow> i \\<Rightarrow> bool"  \\<comment> \\<open>agent-indexed bouletic accessibility (Wants)\\<close>',
        'abbreviation wants :: "e \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "wants a \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. rw a w v \\<longrightarrow> \\<phi> v"',
    ]


def _deontic_block() -> List[str]:
    return [
        'consts d :: "i \\<Rightarrow> i \\<Rightarrow> bool"  \\<comment> \\<open>deontic accessibility (serial)\\<close>',
        'abbreviation obl :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "obl \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. d w v \\<longrightarrow> \\<phi> v"',
        'abbreviation perm :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "perm \\<phi> \\<equiv> \\<lambda>w. \\<exists>v. d w v \\<and> \\<phi> v"',
    ]


def _temporal_block() -> List[str]:
    return [
        'consts t :: "i \\<Rightarrow> i \\<Rightarrow> bool"  \\<comment> \\<open>temporal henceforth relation (refl+trans closure)\\<close>',
        'abbreviation malways :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "malways \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. t w v \\<longrightarrow> \\<phi> v"',
        'abbreviation meventually :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "meventually \\<phi> \\<equiv> \\<lambda>w. \\<exists>v. t w v \\<and> \\<phi> v"',
    ]


def _temporal_def_block() -> List[str]:
    r"""Temporal block with ``t`` **defined** as ``rtranclp n`` (the refl-trans closure
    of the one-step relation), not a ``consts`` constrained by axioms.

    Used by the runner's refute step: with ``t`` determined by ``n``, nitpick searches
    a candidate ``n`` and computes ``t`` itself, so it can actually find a finite
    counter-model to a non-theorem of the Always/Next closure fragment (a ``consts t``
    with an ``rtranclp`` *axiom* leaves nitpick unable to construct the closure).
    Requires the next block (``consts n``) to be emitted first.
    """
    return [
        'definition t :: "i \\<Rightarrow> i \\<Rightarrow> bool" where "t = rtranclp n"  '
        '\\<comment> \\<open>henceforth = reflexive-transitive closure of the one-step n\\<close>',
        'abbreviation malways :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "malways \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. t w v \\<longrightarrow> \\<phi> v"',
        'abbreviation meventually :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "meventually \\<phi> \\<equiv> \\<lambda>w. \\<exists>v. t w v \\<and> \\<phi> v"',
    ]


def _next_consts_block() -> List[str]:
    """Declare the one-step successor relation ``n`` (needed by Next / Until / Since)."""
    return [
        'consts n :: "i \\<Rightarrow> i \\<Rightarrow> bool"  \\<comment> \\<open>one-step temporal successor\\<close>',
    ]


def _next_abbrev_block() -> List[str]:
    """The ``mnext`` box-over-``n`` abbreviation (emitted only when Next occurs)."""
    return [
        'abbreviation mnext :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "mnext \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. n w v \\<longrightarrow> \\<phi> v"',
    ]


def _previous_abbrev_block() -> List[str]:
    r"""``mprevious`` — box over the CONVERSE of the one-step ``n`` (⒴).

    Faithful to :func:`satisfies_modal`'s Previous: "at every immediate PAST
    point", i.e. every ``v`` with ``n v w``. Requires ``n`` to be declared.
    """
    return [
        'abbreviation mprevious :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "mprevious \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. n v w \\<longrightarrow> \\<phi> v"',
    ]


def _past_temporal_block() -> List[str]:
    r"""``mhistorically`` / ``monce`` — box/diamond over the CONVERSE of ``t``.

    Faithful to :func:`satisfies_modal`'s converse-closure readings: ``t`` is
    reflexive, so ``mhistorically`` covers "now and every past point" and
    ``monce`` "now or some past point". The converse of a reflexive+transitive
    relation is reflexive+transitive, so the ``t_refl`` / ``t_trans`` axioms
    constrain the past readings exactly as the future ones — no extra axioms.
    Requires ``t`` to be declared.
    """
    return [
        'abbreviation mhistorically :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "mhistorically \\<phi> \\<equiv> \\<lambda>w. \\<forall>v. t v w \\<longrightarrow> \\<phi> v"',
        'abbreviation monce :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "monce \\<phi> \\<equiv> \\<lambda>w. \\<exists>v. t v w \\<and> \\<phi> v"',
    ]


def _hybrid_block(names: "_IsaNames") -> List[str]:
    """``consts nom_<name> :: i`` — one world constant per nominal (H(@))."""
    out = []
    for name, c in sorted(names.nom.items(), key=lambda kv: kv[1]):
        out.append(f'consts {c} :: "i"  \\<comment> \\<open>the world named by nominal {name}\\<close>')
    return out


def _until_block() -> List[str]:
    r"""``muntil`` — strong "left until right" as a least fixpoint over ``n``.

    Defined inductively so it denotes exactly the FINITE forward paths
    ``w = w0 \<rightarrow> ... \<rightarrow> wn`` (one-step ``n`` edges, n \<ge> 0) with ``psi`` at the
    endpoint and ``phi`` at every earlier point — the faithful counterpart of
    :func:`unicode_logic_kit.semantics.kripke._until_holds` (its depth-first path
    search). A plain box/diamond-over-``t`` abbreviation could NOT capture "phi all
    the way along the path" (on a branching/short-cut frame the interval reading
    over the closure ``t`` differs from the path search); the least fixpoint does,
    so this is faithful to ``satisfies_modal`` on every frame, not just linear ones.
    ``n`` (the one-step relation) must be declared first.
    """
    return [
        'inductive muntil :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> i \\<Rightarrow> bool"',
        '  for phi :: "i \\<Rightarrow> bool" and psi :: "i \\<Rightarrow> bool" where',
        '  muntil_base: "psi w \\<Longrightarrow> muntil phi psi w"',
        '| muntil_step: "phi w \\<Longrightarrow> n w v \\<Longrightarrow> muntil phi psi v '
        '\\<Longrightarrow> muntil phi psi w"',
    ]


def _since_block() -> List[str]:
    r"""``msince`` — past-tense "left since right", the backward mirror of ``muntil``.

    Same least fixpoint but stepping along the CONVERSE of ``n`` (``n v w``: ``v`` is a
    one-step predecessor of ``w``), so it denotes the finite BACKWARD paths matching
    :func:`unicode_logic_kit.semantics.kripke._since_holds`. ``n`` must be declared first.
    """
    return [
        'inductive msince :: "(i \\<Rightarrow> bool) \\<Rightarrow> (i \\<Rightarrow> bool) \\<Rightarrow> i \\<Rightarrow> bool"',
        '  for phi :: "i \\<Rightarrow> bool" and psi :: "i \\<Rightarrow> bool" where',
        '  msince_base: "psi w \\<Longrightarrow> msince phi psi w"',
        '| msince_step: "phi w \\<Longrightarrow> n v w \\<Longrightarrow> msince phi psi v '
        '\\<Longrightarrow> msince phi psi w"',
    ]


#: The declaration of the existence predicate: ``existsAt x w`` says object ``x`` is in
#: the domain of world ``w``. Written once, for :func:`_quant_block` and for the
#: quantifier-free formula whose sort witness (an actualist mode) names it.
_EXISTS_AT_DECL = ('consts existsAt :: "e \\<Rightarrow> i \\<Rightarrow> bool"  '
                   '\\<comment> \\<open>object x exists at world w\\<close>')


def _quant_block(mode: str) -> List[str]:
    """existsAt + actualist mforall/mexists (constant mode makes existsAt total)."""
    return [
        _EXISTS_AT_DECL,
        'abbreviation mforall :: "(e \\<Rightarrow> (i \\<Rightarrow> bool)) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "mforall \\<Phi> \\<equiv> \\<lambda>w. \\<forall>x. existsAt x w \\<longrightarrow> \\<Phi> x w"',
        'abbreviation mexists :: "(e \\<Rightarrow> (i \\<Rightarrow> bool)) \\<Rightarrow> (i \\<Rightarrow> bool)" where',
        '  "mexists \\<Phi> \\<equiv> \\<lambda>w. \\<exists>x. existsAt x w \\<and> \\<Phi> x w"',
    ]


# --------------------------------------------------------------------------- #
# Frame / domain axioms.
# --------------------------------------------------------------------------- #

def _frame_axioms(frame: str) -> List[str]:
    """Alethic-frame axioms on r for the chosen frame system."""
    conds = _FRAMES[frame]
    out = []
    if "refl" in conds:
        out.append('axiomatization where r_refl: "r w w"')
    if "trans" in conds:
        out.append('axiomatization where r_trans: "r w v \\<Longrightarrow> r v u \\<Longrightarrow> r w u"')
    if "sym" in conds:
        out.append('axiomatization where r_sym: "r w v \\<Longrightarrow> r v w"')
    if "serial" in conds:
        out.append('axiomatization where r_serial: "\\<exists>v. r w v"')
    if "eucl" in conds:
        out.append('axiomatization where r_eucl: "r w v \\<Longrightarrow> r w u \\<Longrightarrow> r v u"')
    if "directed" in conds:
        out.append('axiomatization where r_directed: '
                   '"r w v \\<Longrightarrow> r w u \\<Longrightarrow> \\<exists>z. r v z \\<and> r u z"')
    if "connected" in conds:
        out.append('axiomatization where r_conn: '
                   '"r w v \\<Longrightarrow> r w u \\<Longrightarrow> r v u \\<or> r u v"')
    if "functional" in conds:
        # CD: at most one successor.
        out.append('axiomatization where r_func: '
                   '"r w v \\<Longrightarrow> r w u \\<Longrightarrow> v = u"')
    if "dense" in conds:
        out.append('axiomatization where r_dense: '
                   '"r w v \\<Longrightarrow> \\<exists>u. r w u \\<and> r u v"')
    if "shift_refl" in conds:
        out.append('axiomatization where r_shift_refl: '
                   '"r w v \\<Longrightarrow> r v v"')
    if "empty" in conds:
        out.append('axiomatization where r_empty: "\\<not> r w v"')
    if "mckinsey" in conds:
        # McKinsey (.1): the schema □◇P → ◇□P, P and w schematic. There is NO
        # first-order frame condition for it, so the schema IS the axiom —
        # which is precisely what a higher-order route can state.
        out.append('axiomatization where r_mckinsey: '
                   '"(\\<forall>v. r w v \\<longrightarrow> (\\<exists>u. r v u \\<and> P u)) \\<Longrightarrow> '
                   '(\\<exists>v. r w v \\<and> (\\<forall>u. r v u \\<longrightarrow> P u))"')
    if "grz" in conds:
        # Grzegorczyk: □(□(P → □P) → P) → P, P and w schematic; likewise not
        # first-order definable.
        out.append('axiomatization where r_grz: '
                   '"(\\<forall>v. r w v \\<longrightarrow> ((\\<forall>u. r v u \\<longrightarrow> (P u \\<longrightarrow> '
                   '(\\<forall>z. r u z \\<longrightarrow> P z))) \\<longrightarrow> P v)) \\<Longrightarrow> P w"')
    if "loeb" in conds:
        # Gödel–Löb provability: the Löb schema □(□P → P) → □P (P, w free, i.e.
        # universally generalised). Stated over r directly so it needs no abbreviation;
        # transitivity (4) is derivable from it but emitted too for a faithful frame.
        out.append('axiomatization where r_loeb: '
                   '"(\\<forall>v. r w v \\<longrightarrow> '
                   '(\\<forall>u. r v u \\<longrightarrow> P u) \\<longrightarrow> P v) '
                   '\\<Longrightarrow> (\\<forall>v. r w v \\<longrightarrow> P v)"')
    return out


# Conditions expressible as per-agent axiomatization schemas (free vars are
# schematic, i.e. universally generalised — including the agent a).
_AGENT_CONDS = {
    "refl": '{tag}_refl: "{rel} a w w"',
    "trans": '{tag}_trans: "{rel} a w v \\<Longrightarrow> {rel} a v u \\<Longrightarrow> {rel} a w u"',
    "sym": '{tag}_sym: "{rel} a w v \\<Longrightarrow> {rel} a v w"',
    "serial": '{tag}_serial: "\\<exists>v. {rel} a w v"',
    "eucl": '{tag}_eucl: "{rel} a w v \\<Longrightarrow> {rel} a w u \\<Longrightarrow> {rel} a v u"',
}

# The agent-indexed families systems= may constrain: family → (relation const, _Sig flag).
_AGENT_SYSTEM_FAMILIES = {
    "epistemic": ("rk", "uses_epistemic"),
    "doxastic": ("rb", "uses_doxastic"),
    "assertive": ("rs", "uses_assertive"),
    "bouletic": ("rw", "uses_bouletic"),
}


def _agent_system_axioms(rel: str, system: str, family: str) -> List[str]:
    """Per-agent frame axioms constraining an agent-indexed relation (rk/rb/rs/rw).

    Each axiom leaves the agent ``a`` schematic, so the property holds for EVERY
    agent — matching the ``∀A``-quantified axioms of ``to_thf_modal_full``'s
    ``systems=`` and the per-agent relations of ``satisfies_modal``. Only systems
    whose conditions are plain Horn frame properties are accepted; ``GL`` /
    ``S4.2`` / ``S4.3`` need conditions (Löb / directedness / connectedness) that
    this schema set does not express, and silently dropping one would emit a
    WEAKER logic than requested.
    """
    if system not in _FRAMES:
        raise ValueError(
            f"to_isabelle_modal: unknown system {system!r} for {family} "
            f"(use one of {sorted(_FRAMES)}).")
    conds = _FRAMES[system]
    unsupported = [c for c in conds if c not in _AGENT_CONDS]
    if unsupported:
        raise NotImplementedError(
            f"to_isabelle_modal: system {system!r} for {family} needs the frame "
            f"condition(s) {unsupported}, which have no per-agent axiom schema "
            "here; use frame= on the alethic relation for those systems.")
    return ["axiomatization where "
            + _AGENT_CONDS[c].format(rel=rel, tag=rel) for c in conds]


# --------------------------------------------------------------------------- #
# Cross-family bridge axioms (opt-in, ``bridges=``).
# --------------------------------------------------------------------------- #
#
# WHY A SEPARATE OPTION. ``frame=`` constrains the alethic r and ``systems=``
# constrains ONE agent-indexed relation each; both are single-relation frame
# properties. A bridge is a principle relating TWO relations of DIFFERENT modal
# families (knowledge to belief, assertion to belief, obligation to possibility),
# so it cannot be phrased as a ``systems=`` entry — hence its own opt-in option,
# defaulting to off.
#
# WHY THESE CONDITIONS. Each condition below is the EXACT frame correspondent of
# its schema — necessary as well as sufficient — measured by brute force over
# every frame on <= 2 worlds against semantics.kripke.satisfies_modal, not quoted
# from the literature:
#
#   rb subset rk        |= K_a phi -> B_a phi     and rb subset rk does NOT
#                                                 validate B_a phi -> K_a phi,
#                                                 while no condition at all fails
#                                                 to validate K -> B.
#   rb subset rs        |= Say_a phi -> B_a phi   (same two-sided check)
#   d meets r           |= O phi -> <>phi
#
# THE ``d subset r`` TRAP — do NOT "simplify" d_meets_r into an inclusion. The
# frequently quoted ought-implies-can condition ``d subset r`` is measurably the
# WRONG axiom: on its own it does not validate O phi -> <>phi at all (a world with
# no d-successor makes O phi vacuously true while <>phi is false), and ``d subset
# r`` TOGETHER WITH d-seriality validates the strictly stronger [] phi -> O phi
# ("whatever is necessary is obligatory"), which the caller never requested. The
# existential "meet" condition emitted here is exactly right: it subsumes
# d-seriality (every world gets a d-successor) and does not validate [] phi -> O
# phi. ``d_serial`` is still emitted alongside it whenever the deontic family
# occurs — redundant but harmless, and suppressing it would change the documented
# output of :func:`modal_axiom_names`.
#
# ALL ROUTES AGREE, and that is asserted rather than assumed. The guarded
# first-order route ``fol.qml`` emits the same three conditions under the same three
# names, including this meet condition for ``ought_implies_can`` (it realised that
# one as the inclusion ``D subset R`` in an earlier draft, which validated the
# unrequested ``[] phi -> O phi`` and ``P phi -> <>phi``). ``fol.QML_BRIDGES`` and
# ``hol.BRIDGES`` stay SEPARATE registries — ``fol`` must not import ``hol`` — so
# tests/test_hol_bridges.py and tests/test_qml_bridges.py cross-check the two tables
# against each other and against the Kripke oracle, rather than trusting either.
#
# WHY THE VARIABLES ARE BOUND EXPLICITLY (\<And>a w v. ...) rather than left free
# and schematic like _frame_axioms / _AGENT_CONDS. A free variable in an
# axiomatization is generalised ONLY if the name is not already a declared
# constant. The agent slot is the dangerous one: an agent named ``a`` (the
# canonical test agent) emits ``consts a :: "e"``, and a free ``a`` in the axiom
# then resolves to THAT CONSTANT and typechecks, so the inclusion would silently
# hold for one agent instead of all — a weaker logic than requested, with no
# error. A Pure binder shadows the constant inside its scope, so the schema is
# universal whatever the formula's symbols are named. (The pre-existing
# _AGENT_CONDS schemas have the same exposure; changing them is a separate
# change, since their emitted text is pinned by existing tests.)

# Canonical family name -> the _Sig flag that says its relation is declared.
_FAMILY_FLAG = {
    "alethic": "uses_alethic",
    "epistemic": "uses_epistemic",
    "doxastic": "uses_doxastic",
    "assertive": "uses_assertive",
    "bouletic": "uses_bouletic",
    "deontic": "uses_deontic",
}

# Bridge name -> the families it relates (with the operator label to name in an
# error message), a description of the relations, and the Isabelle axiom lines.
# The fact names ``rb_in_rk`` / ``rb_in_rs`` / ``d_meets_r`` deliberately follow
# the existing relation-shaped naming (``n_in_t``, ``t_in_nstar``, ``d_serial``)
# and are reused VERBATIM as the THF formula names in hol.thf_modal, so a single
# grep for a fact name finds both routes.
class _BridgeSpec(TypedDict):
    """One entry of :data:`_BRIDGES`."""

    needs: Tuple[Tuple[str, str], ...]
    schema: str
    rels: str
    lines: List[str]


_BRIDGES: Dict[str, _BridgeSpec] = {
    "knowledge_implies_belief": {
        "needs": (("epistemic", "Knows"), ("doxastic", "Believes")),
        "schema": "K_a phi -> B_a phi",
        "rels": "the doxastic relation rb to the epistemic relation rk",
        "lines": ['axiomatization where rb_in_rk: '
                  '"\\<And>a w v. rb a w v \\<Longrightarrow> rk a w v"'],
    },
    "sincerity": {
        "needs": (("assertive", "Says"), ("doxastic", "Believes")),
        "schema": "Say_a phi -> B_a phi",
        "rels": "the doxastic relation rb to the assertive relation rs",
        "lines": ['axiomatization where rb_in_rs: '
                  '"\\<And>a w v. rb a w v \\<Longrightarrow> rs a w v"'],
    },
    "ought_implies_can": {
        "needs": (("deontic", "Obligatory/Permitted"), ("alethic", "□/◇")),
        "schema": "O phi -> <>phi",
        "rels": "the deontic relation d to the alethic relation r",
        "lines": ['axiomatization where d_meets_r: '
                  '"\\<And>w. \\<exists>v. d w v \\<and> r w v"'],
    },
}

#: The cross-family bridge names accepted by ``bridges=`` (see :func:`_bridge_axioms`).
BRIDGES = tuple(_BRIDGES)


def _validate_bridges(bridges, func: str) -> frozenset:
    """Normalise and validate a ``bridges=`` request; return it as a frozen set.

    ``None`` / empty means "no bridges" (the default). A bare string is rejected
    rather than iterated character-wise — ``bridges="sincerity"`` would otherwise
    silently degrade into a set of unknown one-character names.
    """
    if not bridges:
        return frozenset()
    if isinstance(bridges, str):
        raise ValueError(
            f"{func}: bridges= takes a collection of names, not a single string; "
            f"use bridges=['{bridges}'].")
    requested = frozenset(bridges)
    unknown = sorted(requested - set(_BRIDGES))
    if unknown:
        raise ValueError(
            f"{func}: unknown bridge(s) {unknown} (use one of {sorted(_BRIDGES)}).")
    return requested


def _bridge_axioms(sig: "_Sig", bridges) -> List[str]:
    """Axioms for the requested cross-family bridges, in table order.

    Each bridge adds ONE frame condition relating two relations of different
    modal families; the emitted axiom is the exact correspondent of the schema
    the option is named after (``knowledge_implies_belief`` → ``rb ⊆ rk``,
    ``sincerity`` → ``rb ⊆ rs``, ``ought_implies_can`` → ``∀w. ∃v. d w v ∧ r w v``
    — never the folklore ``d ⊆ r``, see the section comment above). Emission
    follows :data:`_BRIDGES` order, not the caller's set-iteration order, so the
    output is deterministic.

    Honest contract — what a request for a bridge whose partner family does NOT
    occur in the formula does, and why. Such a bridge names a relation that this
    emitter never declares (every relation block is conditional on its operators
    occurring), so the axiom would not even load. There are three possible
    policies and only one of them is honest:

    - *silently skip it*: the caller asked for a logic and would receive a
      strictly WEAKER one with no signal — the exact "silently weakened logic"
      failure this module refuses everywhere else;
    - *declare the relation anyway*: not uniformly conservative, and it fails in
      the STRENGTHENING direction. Measured: ``d_meets_r`` entails
      ``∃v. r w v``, i.e. seriality of the ALETHIC relation, so emitting
      ``ought_implies_can`` for a formula with no ``O``/``P`` but with ``□``/``◇``
      would turn ``□P → ◇P`` from invalid into valid under ``frame='K'`` — a
      silent change to the alethic logic the caller *did* select. (The two
      inclusion bridges happen to be conservative when their partner family is
      absent, but a rule that sometimes emits and sometimes refuses depending on
      the axiom's shape is not predictable from the option name.)
    - *raise*: one uniform rule for every bridge, present and future; the repo's
      established idiom for "this cannot be expressed here as asked" (see the GL
      guard in ``fol.qml.qml_axioms`` and :func:`_agent_system_axioms`); and the
      only policy under which the relation-declaration blocks stay untouched, so
      a bridge is emitted exactly when both relation blocks already are.

    ``ValueError`` — not ``NotImplementedError`` — because the route *can* express
    the bridge; the caller's formula simply does not mention one of the families.
    ``NotImplementedError`` stays reserved for "this route cannot express it".
    """
    requested = _validate_bridges(bridges, "to_isabelle_modal")
    if not requested:
        return []
    out: List[str] = []
    for name, spec in _BRIDGES.items():
        if name not in requested:
            continue
        missing = [op for fam, op in spec["needs"]
                   if not getattr(sig, _FAMILY_FLAG[fam])]
        if missing:
            raise ValueError(
                f"to_isabelle_modal: the bridge {name!r} relates {spec['rels']}, "
                f"but the formula contains no {' / '.join(missing)} operator, so "
                "that relation is never declared. Emitting the axiom would not "
                "load; declaring the relation anyway is not conservative "
                "(d_meets_r entails seriality of the alethic r, which would "
                "silently make []P -> <>P valid under frame='K'); and skipping it "
                "would emit a weaker logic than requested. Drop the bridge, or "
                "state the formula in both families.")
        out += spec["lines"]
    return out


def _temporal_axioms() -> List[str]:
    """t is the refl+trans (henceforth) relation, matching satisfies_modal's closure."""
    return [
        'axiomatization where t_refl: "t w w"',
        'axiomatization where t_trans: "t w v \\<Longrightarrow> t v u \\<Longrightarrow> t w u"',
    ]


def _next_in_temporal_axiom() -> List[str]:
    """Link the one-step successor n to the henceforth relation t.

    In ``satisfies_modal`` ``Always`` / ``Eventually`` close over the *same*
    one-step ``"temporal"`` relation that ``Next`` reads, so every one-step
    successor is henceforth-reachable and ``Always(P) → Next(P)`` is valid.
    Without this axiom the emitted ``n`` and ``t`` are decoupled and that
    entailment fails, breaking faithfulness; the axiom restores it.
    """
    return ['axiomatization where n_in_t: "n w v \\<Longrightarrow> t w v"']


def _temporal_next_closure_axiom() -> List[str]:
    r"""Pin the henceforth relation ``t`` to the reflexive-transitive CLOSURE of ``n``.

    ``n_in_t`` gives ``n ⊆ t`` and the temporal axioms make ``t`` reflexive+transitive,
    so ``n** ⊆ t``. This adds the converse ``t ⊆ n**`` (``rtranclp n``), so ``t = n**``
    EXACTLY — matching :func:`satisfies_modal`, which reads ``Always`` / ``Eventually``
    over the reflexive-transitive *closure* of the one-step ``"temporal"`` relation.
    Without it ``t`` may be any refl-trans superset of ``n``, and a formula valid only
    because ``t = closure(n)`` (e.g. the temporal induction ``(p ∧ G(p→Xp)) → Gp``) is
    spuriously refutable in the embedding — a **false INVALID** under the runner.
    """
    return ['axiomatization where t_in_nstar: "t w v \\<Longrightarrow> rtranclp n w v"']


def _deontic_axioms() -> List[str]:
    """Standard Deontic Logic KD: the deontic relation is serial."""
    return ['axiomatization where d_serial: "\\<exists>v. d w v"']


def _domain_axioms(mode: str) -> List[str]:
    """existsAt domain-regime axioms (only meaningful when quantifiers occur)."""
    out = []
    if mode in _CONSTANT_MODES:
        out.append('axiomatization where const_dom: "existsAt x w"')
    else:
        # actualist: keep every world's domain non-empty (matches qml nonempty_dom).
        out.append('axiomatization where nonempty_dom: "\\<exists>x. existsAt x w"')
        if mode in ("increasing", "cumulative"):
            out.append('axiomatization where cumul_dom: "existsAt x w \\<Longrightarrow> r w v \\<Longrightarrow> existsAt x v"')
        elif mode == "decreasing":
            out.append('axiomatization where decr_dom: "existsAt x v \\<Longrightarrow> r w v \\<Longrightarrow> existsAt x w"')
        # "varying": no monotonicity axiom.
    return out


def _sort_consts(original: Node, names: "_IsaNames") -> List[str]:
    """Isabelle constant names of the sorts ``original`` quantifies over.

    Takes the UNrelativized formula, because after ``_relativize`` a sort is no
    longer distinguishable from any other unary predicate. Reuses
    :func:`~unicode_logic_kit.fol._msfl_nodes.nonempty_sort_axioms`'s own scan (as
    :func:`~unicode_logic_kit.fol.qml._sort_names_used` does) so this route and the
    classical one can never disagree about which sorts a formula uses, then maps
    each through the de-colliding resolver so the axiom names the same ``consts``
    the lifted goal does. A sort the relativized formula never mentions as a
    unary atom — it has no ``consts`` line — is skipped rather than referenced.
    """
    out: List[str] = []
    for axiom in nonempty_sort_axioms(original):
        assert isinstance(axiom, Quantifier) and isinstance(axiom.formula, Atom)   # ∃x S(x)
        const = names.pred.get((axiom.formula.predicate, 1))
        if const is not None and const not in out:
            out.append(const)
    return out


def _names_with_sort_facts(relativized: Node, original: Node,
                           reserved=frozenset()) -> "_IsaNames":
    """The constant-name resolver of ``relativized``, extended by the sort facts of ``original``.

    ``relativized`` is the formula the theory is lifted from; in it a sorted
    constant ``c:S`` has become the plain ``c`` and the guard ``S`` is mentioned only
    if some sorted QUANTIFIER used it. A sort that occurs only through a sorted
    constant would therefore get neither a ``consts`` line nor a name for its
    axioms. Resolving over ``relativized`` together with the membership atom
    ``S(c)`` of every sorted constant declares that guard too — the very name the
    membership axiom and the non-emptiness axiom then use. A formula without a sorted
    constant is resolved over ``relativized`` itself, so its names and declarations
    are exactly what they were. ``reserved`` is the set of names no symbol of the formula
    may take (see :func:`_axiom_variable_names`).
    """
    scope = relativized
    for atom in sort_membership_axioms(original):
        scope = And(scope, atom)
    return _IsaNames(scope, reserved)


def _sort_members(original: Node, names: "_IsaNames") -> List[Tuple[str, str]]:
    """``(guard constant, individual constant)`` of every sorted constant of ``original``.

    One pair per distinct ``c:S``, in first-occurrence order (the order of
    :func:`~unicode_logic_kit.fol._msfl_nodes.sort_membership_axioms`), each name
    taken from ``names`` — which must come from :func:`_names_with_sort_facts`, so
    both are declared and agree with the ones the lifted goal uses.
    """
    out: List[Tuple[str, str]] = []
    for atom in sort_membership_axioms(original):
        assert isinstance(atom, Atom) and isinstance(atom.args[0], Constant)    # ``S(c)``
        pair = (names.pred[(atom.predicate, 1)], names.constant(atom.args[0].name))
        if pair not in out:
            out.append(pair)
    return out


def _sort_member_axioms(members: Sequence[Tuple[str, str]]) -> List[str]:
    r"""Membership of every sorted constant in its sort, at EVERY world and unguarded.

    ``c:S`` denotes an element of ``S`` (the many-sorted reading every route of the
    kit shares, :func:`~unicode_logic_kit.fol._msfl_nodes.sort_membership_axioms`), and
    a constant is a rigid designator, so ``S c w`` holds at every world ``w`` —
    ``w`` is free, hence universally quantified by ``axiomatization``, exactly as in
    the ``nonempty_sort`` lines. It is NOT guarded by ``existsAt c w``, in any
    mode: a constant may lie outside the local domain (the route's reading of a
    constant, see :mod:`unicode_logic_kit.fol.qml`), and the guarded form would never
    fire in the modes where that matters. Without the line a countermodel with
    ``socrates`` outside ``human`` refutes
    ``∀x:Human Mortal(x) → Mortal(socrates:Human)`` in the constant-domain mode,
    which the plain-FOL routes call valid.

    The facts are named ``sort_member<i>``, a family distinct from
    ``nonempty_sort<i>``, so :func:`modal_axiom_names` lists them separately.
    """
    return [f'axiomatization where sort_member{i}: "{sort} {const} w"'
            for i, (sort, const) in enumerate(members)]


def _nonempty_sort_axioms(sorts: Sequence[str], mode: str) -> List[str]:
    r"""Per-world non-emptiness for every sort the source formula quantifies over.

    ``_relativize`` turns ``∀x:S φ`` into ``∀x (S(x) → φ)``, which leaves the sort
    guard an ordinary WORLD-RELATIVE predicate — so without this axiom nothing
    forces ``S`` to hold of anything at a world, and ``∀x:S P(x) → ∃x:S P(x)``
    comes out unprovable here while the classical many-sorted routes call it
    valid (``fol._msfl_nodes.nonempty_sort_axioms`` adds the same convention
    there, and :func:`~unicode_logic_kit.fol.qml.qml_axioms` the same per-world
    version). ``w`` is free, i.e. implicitly universally quantified over worlds
    by ``axiomatization``, so the sort is non-empty at EVERY world, matching the
    qml route rather than merely fixing the verdict at one.

    Under an actualist ``mode`` the witness must also EXIST at the world: a
    witness outside the local domain cannot instantiate the ``existsAt``-guarded
    ``mexists``, so the bare version would not restore the entailment there.
    """
    out: List[str] = []
    for i, sort in enumerate(sorts):
        body = (f"\\<exists>x. existsAt x w \\<and> {sort} x w"
                if mode not in _CONSTANT_MODES else f"\\<exists>x. {sort} x w")
        out.append(f'axiomatization where nonempty_sort{i}: "{body}"')
    return out


def _collect_axioms(sig: "_Sig", frame: str, mode: str,
                    temporal_closure: bool, temporal_def: bool = False,
                    systems: Optional[dict] = None,
                    bridges: Optional[Iterable[str]] = None,
                    sorts: Sequence[str] = (),
                    members: Sequence[Tuple[str, str]] = ()) -> List[str]:
    """All ``axiomatization where ...`` lines the theory emits, in emission order.

    Centralised so the proof emitter and :func:`modal_axiom_names` agree on exactly
    which axioms are in scope (the proof must ``using`` precisely these to discharge
    an axiom-dependent validity). When ``temporal_def`` makes ``t = rtranclp n`` a
    definition (Always/Eventually + Next), the temporal/next closure axioms become
    theorems and are omitted. ``systems`` optionally constrains the agent-indexed
    relations (see :func:`isabelle_modal_theory`); a family whose operators do not
    occur in the formula is skipped (its relation is not even declared).

    ``bridges`` optionally adds the opt-in CROSS-family axioms (see
    :func:`_bridge_axioms`). Unlike a ``systems=`` family, a bridge whose partner
    family is absent is NOT skipped — it raises, because a bridge constrains two
    relations and skipping it would silently emit a weaker logic. The bridge block
    is APPENDED after the temporal axioms, so every pre-existing
    :func:`modal_axiom_names` result keeps its exact content *and* order.
    """
    # t = rtranclp n needs only t to be IN USE: for a formula without Next/
    # Until/Since the one-step n is simply unconstrained and nitpick constructs
    # the closure itself — exactly what lets it refute non-theorems of the
    # pure closure fragment (④/Ⓘ included) instead of quasi_genuine failure.
    use_temporal_def = temporal_def and sig.uses_temporal
    axioms: List[str] = []
    if sig.uses_alethic:
        axioms += _frame_axioms(frame)
    for family, system in sorted((systems or {}).items()):
        if family not in _AGENT_SYSTEM_FAMILIES:
            raise ValueError(
                f"to_isabelle_modal: unknown systems family {family!r} "
                f"(use one of {sorted(_AGENT_SYSTEM_FAMILIES)}).")
        rel, flag = _AGENT_SYSTEM_FAMILIES[family]
        if getattr(sig, flag):
            axioms += _agent_system_axioms(rel, system, family)
    if sig.uses_deontic:
        axioms += _deontic_axioms()
    if not use_temporal_def:
        if sig.uses_temporal and temporal_closure:
            axioms += _temporal_axioms()
        # When the one-step relation n co-occurs with Always/Eventually (t) — because
        # Next, Until, or Since is present — link n into t so t and the n-based
        # operators agree (t denotes the closure of the SAME one-step relation the
        # path-search Until/Since and Next read), keeping the oracle-valid
        # Always(P) -> Next(P) and the Always/Until interplay theorems of the theory...
        if sig.uses_temporal and sig.needs_next_rel:
            axioms += _next_in_temporal_axiom()
            # ...and, when t is the closure relation, pin t = n** exactly (not merely a
            # refl-trans superset of n), so satisfies_modal-valid temporal-induction
            # formulas are not spuriously refuted (false INVALID).
            if temporal_closure:
                axioms += _temporal_next_closure_axiom()
    axioms += _bridge_axioms(sig, bridges)
    if sig.has_quant:
        axioms += _domain_axioms(mode)
    # After the domain axioms, so `existsAt` is already constrained when an
    # actualist sort witness refers to it, and so every pre-existing
    # modal_axiom_names result keeps its exact content and order (a formula
    # with no many-sorted node yields no sorts and no extra line).
    axioms += _nonempty_sort_axioms(sorts, mode)
    # Then the sorted constants' membership (a formula without a sorted constant
    # has none, so its axiom list is unchanged).
    axioms += _sort_member_axioms(members)
    return axioms


_ISABELLE_MACRO = re.compile(r"\\<[A-Za-z^]+>")
_ONE_LETTER_NAME = re.compile(r"\b[a-z]\b")


def _axiom_variable_names(sig: "_Sig", original: Node, frame: str, mode: str,
                          temporal_closure: bool, temporal_def: bool = False,
                          systems: Optional[dict] = None,
                          bridges: Optional[Iterable[str]] = None) -> frozenset:
    r"""The one-letter names the axioms and inductive definitions of THIS theory mention.

    The fixed lines of a theory write their variables free and one letter long
    (``r_eucl: "r w v ⟹ r w u ⟹ r v u"``, ``const_dom: "existsAt x w"``,
    ``rk_refl: "rk a w w"``, the world ``w`` of the sort facts, the ``w`` and ``v`` of the
    introduction rules of ``muntil``). ``axiomatization`` generalises a free name only if no
    constant of that name is declared, so a constant, predicate, function or sort of the
    user spelled like one of them would be read INSTEAD of the variable: ``consts x ::
    "e"`` turns ``existsAt x w`` into a statement about that one constant, and the regime it
    was meant to state (every object exists at every world) is gone. The theory therefore
    never gives such a name to a symbol of the user.

    The names are read off the text of the axioms the theory is going to emit (the sort
    facts with placeholders for the user's names), so a line added to the module is
    covered without being listed here. Only the lines that are in the theory count: a
    formula without a modality, a quantifier or a sort has no axiom, and its symbols keep
    their natural spelling.
    """
    sorts = ("SORT",) if nonempty_sort_axioms(original) else ()
    members = (("SORT", "CONST"),) if sort_membership_axioms(original) else ()
    lines = list(_collect_axioms(sig, frame, mode, temporal_closure, temporal_def, systems,
                                 bridges, sorts, members))
    if sig.uses_until:
        lines += _until_block()
    if sig.uses_since:
        lines += _since_block()
    found: set = set()
    for line in lines:
        found.update(_ONE_LETTER_NAME.findall(_ISABELLE_MACRO.sub(" ", line)))
    return frozenset(found)


def _proof_lines(tactic: str, axiom_ids: List[str]) -> List[str]:
    """The proof block for ``tactic``, bringing the frame/domain axioms into scope.

    For a ``by``-style tactic (:data:`_BY_TACTICS`) we prepend ``using <axioms>`` so
    ``blast`` / ``auto`` / ``metis`` can actually use them; ``sledgehammer`` / ``oops``
    / ``sorry`` are emitted verbatim.
    """
    body = ISABELLE_TACTICS[tactic]
    if tactic in _BY_TACTICS and axiom_ids:
        return ["  using " + " ".join(axiom_ids), body]
    return [body]


# --------------------------------------------------------------------------- #
# Type declarations for the discovered signature.
# --------------------------------------------------------------------------- #

def _signature_decls(names: "_IsaNames") -> List[str]:
    """Emit ``consts`` declarations for predicates, object constants, functions.

    Draws each constant's name from the de-colliding resolver, so distinct source
    symbols never share a ``consts`` declaration (Isabelle rejects duplicate consts).
    """
    out = []
    for (name, arity), c in sorted(names.pred.items(), key=lambda kv: kv[1]):
        typ = " \\<Rightarrow> ".join(["e"] * arity + ["i \\<Rightarrow> bool"])
        out.append(f'consts {c} :: "{typ}"')
    for name, c in sorted(names.const.items(), key=lambda kv: kv[1]):
        out.append(f'consts {c} :: "e"')
    for (name, arity), c in sorted(names.func.items(), key=lambda kv: kv[1]):
        typ = " \\<Rightarrow> ".join(["e"] * (arity + 1))
        out.append(f'consts {c} :: "{typ}"')
    return out


# --------------------------------------------------------------------------- #
# Public entry points.
# --------------------------------------------------------------------------- #

def _validate(mode: str, frame: str, tactic: str) -> None:
    if frame not in _FRAMES:
        raise ValueError(
            f"to_isabelle_modal: unknown frame {frame!r} (use one of {sorted(_FRAMES)}).")
    if mode not in _ACTUALIST_MODES and mode not in _CONSTANT_MODES:
        raise ValueError(
            f"to_isabelle_modal: unknown mode {mode!r} "
            f"(use one of {sorted(_ACTUALIST_MODES | _CONSTANT_MODES)}).")
    if tactic not in ISABELLE_TACTICS:
        raise ValueError(
            f"to_isabelle_modal: unknown tactic {tactic!r} "
            f"(use one of {sorted(ISABELLE_TACTICS)}).")


def isabelle_modal_theory(
    formula: Node,
    mode: str = "constant",
    frame: str = "K",
    tactic: str = "sledgehammer",
    theory_name: str = "ModalEmbedding",
    temporal_closure: bool = True,
    proof: Optional[str] = None,
    temporal_def: bool = False,
    systems: Optional[dict] = None,
    bridges: Optional[Iterable[str]] = None,
) -> str:
    """Emit a complete, loadable Isabelle/HOL theory shallow-embedding ``formula``.

    The returned string is a full ``theory <theory_name> imports Main begin ... end``
    that:

    - declares the world type ``i`` and the accessibility relations actually used
      (alethic ``r``; **agent-indexed** epistemic ``rk`` / doxastic ``rb`` of type
      ``'a \\<Rightarrow> i \\<Rightarrow> i \\<Rightarrow> bool``; deontic ``d``; temporal henceforth ``t`` and
      one-step ``n``);
    - defines every lifted operator (``mnot mand mor mimp miff mbox mdia``, the
      agent-indexed ``knows`` / ``believes``, ``obl`` / ``perm``, ``malways`` /
      ``meventually`` / ``mnext``, the ``existsAt``-guarded ``mforall`` / ``mexists``,
      and ``mvalid``) as Isabelle abbreviations;
    - emits the frame axioms for ``frame`` (K/T/S4/S5/KD/KD45), the domain-regime
      axioms for ``mode``, and (when ``temporal_closure``) the refl+trans axioms on
      the temporal relation ``t`` so it denotes the henceforth (closure) relation,
      faithfully to :func:`satisfies_modal`;
    - states the formula as a **real** ``lemma "\\<lfloor> ... \\<rfloor>"`` whose body is the
      *lifted* embedding (not a ``to_unicode_str`` dump in a comment), followed by
      the proof text for ``tactic``;
    - for a many-sorted formula, states that every sort the formula uses is
      non-empty (``nonempty_sort<i>``) and that every sorted constant ``c:S`` is an
      element of ``S`` at EVERY world (``sort_member<i>``: ``S c w``, unguarded by
      ``existsAt``, because a constant is rigid and may lie outside the domain of a
      world). A sort that occurs only through a sorted constant gets its guard
      declared too. A formula without a sorted constant gets no ``sort_member`` line
      and its text is unchanged.

    Args:
        formula: the modal AST node to embed.
        mode: object-quantifier domain regime — ``constant`` / ``possibilist`` or
            ``varying`` / ``increasing`` / ``cumulative`` / ``decreasing``.
        frame: alethic frame system in {K, T, S4, S5, KD, KD45}.
        tactic: a key of :data:`ISABELLE_TACTICS`. The default ``"sledgehammer"``
            emits a Sledgehammer hook plus ``oops`` so the theory loads without
            claiming a proof; ``"metis"`` / ``"auto"`` / ``"blast"`` / ``"smt"`` emit a
            ``by ...`` proof. For these ``by``-style tactics the proof is prefixed
            with ``using <frame/domain axioms>`` so an axiom-dependent validity
            (T/S4/S5/KD/KD45, temporal closure, domain regime) can actually
            discharge — a bare ``axiomatization`` fact is not in the default claset.
            ``"sorry"`` admits the goal.
        theory_name: the Isabelle theory name (must match the .thy filename).
        proof: an explicit proof block to emit verbatim in place of the ``tactic``
            preset (used by the Isabelle runner to splice in a prove-battery or a
            ``nitpick`` invocation). When ``None`` the ``tactic`` preset is used.
        temporal_closure: when True, constrain ``t`` to be reflexive+transitive so
            ``Always`` / ``Eventually`` denote the henceforth (refl-trans-closure)
            reading of :func:`satisfies_modal`. ``Next`` always uses the one-step
            relation ``n`` regardless.
        systems: optional per-family frame systems for the AGENT-INDEXED relations,
            e.g. ``{"epistemic": "S5", "doxastic": "KD45"}`` (families:
            ``epistemic`` rk, ``doxastic`` rb, ``assertive`` rs, ``bouletic`` rw;
            values from {K, T, B, S4, S5, KD, KD45}). Each axiom leaves the agent
            schematic, so the property holds per agent — mirroring
            ``to_thf_modal_full``'s parameter of the same name. A family whose
            operators do not occur in the formula is skipped.
        bridges: optional collection of CROSS-family bridge names (see
            :data:`BRIDGES`), **off by default**:

            - ``"knowledge_implies_belief"`` — schema ``K_a φ → B_a φ``, frame
              correspondent ``rb ⊆ rk`` (axiom ``rb_in_rk``);
            - ``"sincerity"`` — schema ``Say_a φ → B_a φ``, correspondent
              ``rb ⊆ rs`` (axiom ``rb_in_rs``);
            - ``"ought_implies_can"`` — schema ``Oφ → ◇φ``, correspondent
              ``∀w. ∃v. d w v ∧ r w v`` (axiom ``d_meets_r``). Deliberately NOT
              the folklore ``d ⊆ r``, which measurably fails to validate
              ``Oφ → ◇φ`` on its own and, with seriality, over-validates
              ``□φ → Oφ``.

            Each condition is the exact correspondent of its schema, so the
            bridge adds precisely that principle and nothing stronger. Requesting
            a bridge whose partner family does not occur in the formula raises
            ``ValueError`` (its relation is never declared; skipping would emit a
            weaker logic and declaring it anyway is not conservative) — see
            :func:`_bridge_axioms`.

    Returns:
        The theory text (newline-terminated).

    Note:
        The toolkit only *emits* this theory — it does not run Isabelle or
        Sledgehammer. First-order modal logic is undecidable, so emission proves
        nothing; an external prover must discharge the lemma.
    """
    _validate(mode, frame, tactic)
    # Reject a bare string / an unknown bridge name BEFORE any emission work, so a
    # typo fails fast rather than after the formula has been scanned and lifted.
    requested_bridges = _validate_bridges(bridges, "to_isabelle_modal")

    # A numeral is a constant identified by its value (1 and 1.0 are one), named ``n1``:
    # a user constant spelled like it is refused, not merged with it.
    [formula], _ = numerals_as_constants([formula], where="to_isabelle_modal",
                                         spell=prefixed_numeral_name)

    # A many-sorted formula (SortedQuantifier / SortedConstant) is relativized
    # ONCE, here, into the guarded plain FOL fol.to_fol also builds (∀x:S φ ->
    # ∀x (S(x) -> φ), etc.) — before _scan/_lift ever see it, rather than
    # adding a recursive case to either: the resulting sort-guard atom is an
    # ordinary unary predicate, which _scan/_lift already handle like any
    # other atom (see fol.qml's module docstring for the identical choice and
    # why "once, up front" also catches a SortedConstant anywhere in the
    # formula, not only directly under a SortedQuantifier).
    original = formula
    # A counting quantifier (a sorted one is a guarded Count once relativized) and
    # Contrast are read by their classical definitions, as fol.qml reads them.
    formula = _reduce_nl_nodes(formula._relativize([]))
    # Rigid identity (qml's reading): `≠` -> `¬(=)`, a non-binary `=` refused. A formula
    # without an identity atom is returned unchanged.
    formula = _lower_identity(formula, "to_isabelle_modal")

    sig = _Sig()
    _scan(formula, sig)               # which modalities occur (relation/operator blocks)
    # de-colliding constant names (decls + usages agree); extended by the guard of a
    # sort that occurs only through a sorted constant, so that guard is declared.
    names = _names_with_sort_facts(
        formula, original,
        _axiom_variable_names(sig, original, frame, mode, temporal_closure, temporal_def,
                              systems, bridges))
    sort_consts = _sort_consts(original, names)
    body = _lift(formula, names)  # may raise on an unsupported node — do before emitting.

    lines: List[str] = []
    lines.append(f"theory {theory_name}")
    lines.append("  imports Main")
    lines.append("begin")
    lines.append("")
    lines.append("(* Shallow semantical embedding (Benzmüller-style) of a quantified modal *)")
    lines.append(f"(* formula. mode={mode}, frame={frame}, tactic={tactic}. *)")
    lines.append("(* The toolkit EMITS this theory; it does not run Isabelle/Sledgehammer.  *)")
    lines.append("(* First-order modal logic is undecidable: an external prover must close  *)")
    lines.append("(* the lemma. Equality =/<> is RIGID identity: HOL's own =, no world      *)")
    lines.append("(* argument, as in the first-order embedding (fol.qml).                   *)")
    if requested_bridges:
        # Comment only — the bridge AXIOMS are emitted with the other axioms below.
        named = ", ".join(n for n in _BRIDGES if n in requested_bridges)
        lines.append(f"(* cross-family bridges: {named} *)")
    lines.append("")
    lines.append("typedecl i  \\<comment> \\<open>the type of worlds\\<close>")
    lines.append("typedecl e  \\<comment> \\<open>the type of entities (objects and agents)\\<close>")
    # NOTE the fixed entity type: with a POLYMORPHIC 'a, Isabelle gives every
    # occurrence of an agent constant its own type instance, so the two
    # ``says a`` in ``Say_a(P→Q) → (Say_a P → Say_a Q)`` would read two
    # INDEPENDENT relation instances and nitpick could "genuinely" refute the
    # K axiom — a false INVALID observed live. One monomorphic e removes it.
    lines.append("")

    # Relations + lifted operators for the modalities that actually occur.
    if sig.uses_alethic:
        lines += _alethic_block()
        lines.append("")
    if sig.uses_epistemic:
        lines += _epistemic_block()
        lines.append("")
    if sig.uses_doxastic:
        lines += _doxastic_block()
        lines.append("")
    if sig.uses_assertive:
        lines += _assertive_block()
        lines.append("")
    if sig.uses_bouletic:
        lines += _bouletic_block()
        lines.append("")
    if sig.uses_deontic:
        lines += _deontic_block()
        lines.append("")
    # When ``temporal_def`` and BOTH Always/Eventually (t) and Next (n) occur, the
    # henceforth relation is DEFINED as the reflexive-transitive closure of n
    # (``t = rtranclp n``) rather than a ``consts`` constrained by axioms — so nitpick
    # can determine t from a candidate n and actually refute non-theorems of the
    # closure fragment. n must be declared before t's definition references it.
    use_temporal_def = temporal_def and sig.uses_temporal
    # The one-step relation n is declared once when Next/Previous/Until/Since
    # needs it — or when the temporal definition t = rtranclp n references it;
    # the mnext/mprevious abbreviations only when their operator occurs.
    if sig.needs_next_rel or use_temporal_def:
        lines += _next_consts_block()
        if sig.uses_next:
            lines += _next_abbrev_block()
        if sig.uses_previous:
            lines += _previous_abbrev_block()
        lines.append("")
    if sig.uses_temporal:
        lines += _temporal_def_block() if use_temporal_def else _temporal_block()
        if sig.uses_past:
            lines += _past_temporal_block()
        lines.append("")
    if sig.uses_hybrid:
        lines += _hybrid_block(names)
        lines.append("")
    # Inductive least-fixpoint definitions for the binary interval operators; they
    # step over n (declared above), so they follow it.
    if sig.uses_until:
        lines += _until_block()
        lines.append("")
    if sig.uses_since:
        lines += _since_block()
        lines.append("")

    # Connectives + validity (always present).
    lines += _CORE_ABBREVS
    lines.append("")
    if sig.has_quant:
        lines += _quant_block(mode)
        lines.append("")
    elif sort_consts and mode in _ACTUALIST_MODES:
        # An actualist sort witness (``_nonempty_sort_axioms``) names ``existsAt``;
        # a formula with no quantifier has no ``_quant_block`` to declare it.
        lines.append(_EXISTS_AT_DECL)
        lines.append("")
    lines += _VALID_ABBREV
    lines.append("")

    # Signature of the user's predicates / constants / functions.
    decls = _signature_decls(names)
    if decls:
        lines += decls
        lines.append("")

    # Axioms.
    axioms = _collect_axioms(sig, frame, mode, temporal_closure, temporal_def,
                             systems, bridges, sort_consts,
                             _sort_members(original, names))
    if axioms:
        lines += axioms
        lines.append("")

    # The real lemma. Its proof brings the frame/domain axioms into scope (see
    # _proof_lines) so an axiom-dependent validity actually discharges; an explicit
    # ``proof`` override (used by the runner's prove-battery / nitpick) wins.
    lines.append(f'lemma modal_goal: "\\<lfloor> {body} \\<rfloor>"')
    if proof is not None:
        lines.append(proof.rstrip("\n"))
    else:
        lines += _proof_lines(tactic, _axiom_names(axioms))
    lines.append("")
    lines.append("end")
    return "\n".join(lines) + "\n"


def modal_axiom_names(
    formula: Node,
    mode: str = "constant",
    frame: str = "K",
    temporal_closure: bool = True,
    systems: Optional[dict] = None,
    bridges: Optional[Iterable[str]] = None,
) -> List[str]:
    """The names of the ``axiomatization`` facts the emitted theory would declare.

    These are exactly the frame / domain / temporal-link / agent-system / bridge
    axioms in scope for the proof of ``modal_goal``. The Isabelle runner needs them
    to build a ``using <axioms> by <method>`` proof (or to know none are required),
    so this exposes the same computation :func:`isabelle_modal_theory` uses
    internally.

    Passing ``bridges`` here is load-bearing, not cosmetic: an ``axiomatization``
    fact is not in the default claset/simpset, so a validity that holds only
    because of a bridge (``K_a P → B_a P`` under ``knowledge_implies_belief``, say)
    cannot be discharged by a ``by blast`` that does not ``using rb_in_rk`` — the
    same failure mode the :data:`_BY_TACTICS` comment documents for the frame
    axioms.
    """
    _validate(mode, frame, "oops")
    # The same numeral rule as isabelle_modal_theory: a numeral spelled like a constant is refused.
    [formula], _ = numerals_as_constants([formula], where="modal_axiom_names",
                                         spell=prefixed_numeral_name)
    sig = _Sig()
    # Relativize first, same as isabelle_modal_theory — _scan's has_quant flag
    # only needs to know a quantifier occurs, sorted or not, and a sort guard
    # is an ordinary atom to it either way; see that function's comment.
    relativized = _lower_identity(_reduce_nl_nodes(formula._relativize([])), "modal_axiom_names")
    _scan(relativized, sig)
    names = _names_with_sort_facts(
        relativized, formula,
        _axiom_variable_names(sig, formula, frame, mode, temporal_closure, False,
                              systems, bridges))
    return _axiom_names(_collect_axioms(
        sig, frame, mode, temporal_closure, systems=systems, bridges=bridges,
        sorts=_sort_consts(formula, names),
        members=_sort_members(formula, names)))


def to_isabelle_modal(
    formula: Node,
    mode: str = "constant",
    frame: str = "K",
    tactic: str = "sledgehammer",
    temporal_closure: bool = True,
    proof: Optional[str] = None,
    systems: Optional[dict] = None,
    bridges: Optional[Iterable[str]] = None,
) -> str:
    """Emit a complete, loadable Isabelle/HOL theory embedding ``formula`` (real lemma).

    This is the genuine replacement for the old skeleton stub: it returns a full
    ``theory ModalEmbedding imports Main begin ... end`` with all lifted operators
    defined as abbreviations and the formula stated as a **real** ``lemma`` (not a
    comment). See :func:`isabelle_modal_theory` for the parameters; this thin
    wrapper fixes ``theory_name="ModalEmbedding"`` to match the historical
    signature ``to_isabelle_modal(formula, mode, frame)``.

    ``bridges`` is the opt-in cross-family option (``knowledge_implies_belief`` /
    ``sincerity`` / ``ought_implies_can``, see :data:`BRIDGES`); it is off by
    default and raises ``ValueError`` when the formula does not mention both of a
    requested bridge's families.

    Honesty: the toolkit emits the theory but never runs Isabelle/Sledgehammer.
    First-order modal logic is undecidable, so emission proves nothing — an
    external prover must discharge the lemma. Propositional modal K/T/S4/S5 are
    decidable, but this emitter does not itself decide them.
    """
    return isabelle_modal_theory(
        formula, mode=mode, frame=frame, tactic=tactic,
        theory_name="ModalEmbedding", temporal_closure=temporal_closure, proof=proof,
        systems=systems, bridges=bridges)
