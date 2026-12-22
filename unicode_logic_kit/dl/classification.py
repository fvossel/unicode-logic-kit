"""TBox classification: the named-concept subsumption hierarchy, as a pure reduction
to :func:`unicode_logic_kit.dl.tableau.subsumes`.

Given a TBox, :func:`classify` collects every named (:class:`~unicode_logic_kit.dl.concepts.Atomic`)
concept mentioned in it, decides the full pairwise subsumption matrix over those names
with the already-tested ``subsumes``, and turns that matrix into the structure an OWL
reasoner's classifier reports: equivalence classes (for concepts a TBox happens to make
synonyms), a transitively-reduced Hasse diagram of direct parents/children, and the
free transitive closure (``ancestors``). No new tableau completion rules are added —
correctness rides entirely on ``subsumes``'s existing soundness and completeness for ALC.

Public API: :class:`Classification`, :func:`classify`.
"""

from dataclasses import dataclass
from typing import Dict, FrozenSet, Iterable, Iterator, List, Optional, Set

from .concepts import Concept, Atomic, subconcepts
from .tableau import (
    TBox, subsumes, _reject_inputs, _reject_role_box, _tbox_class_expressions,
)
from .._deadline import time_limited


@dataclass(frozen=True)
class Classification:
    """The named-concept subsumption hierarchy of a TBox (see :func:`classify`).

    Every key and every member of every value is a *canonical name*: the
    lexicographically smallest name in its mutual-subsumption equivalence class, so
    that a TBox with synonyms (``Bachelor ≡ Man ⊓ ¬Married``) still reports one node
    per distinct concept rather than one per name.
    """

    equivalents: Dict[str, FrozenSet[str]]
    """Canonical name -> its full synonym set (itself included)."""

    parents: Dict[str, FrozenSet[str]]
    """Canonical name -> its *direct* super-concept names (the Hasse diagram)."""

    children: Dict[str, FrozenSet[str]]
    """Canonical name -> its *direct* sub-concept names (the Hasse diagram)."""

    ancestors: Dict[str, FrozenSet[str]]
    """Canonical name -> ALL (transitively closed) super-concept names."""


def _atomic_names(concept: Concept) -> Iterator[str]:
    """Every :class:`Atomic` name occurring in ``concept``.

    A role, an individual, a data property and a data range name no class and
    contribute nothing. Whether the concept is one the reduction to ``subsumes`` decides
    is not asked here: :func:`classify` has run the tableau's own concept guard over
    every class expression before it reads a name.
    """
    return (node.name for node in subconcepts(concept) if isinstance(node, Atomic))


def _equivalence_classes(names: List[str], holds) -> List[Set[str]]:
    """Connected components of the mutual-subsumption graph over ``names``."""
    adjacency: Dict[str, Set[str]] = {n: set() for n in names}
    for a in names:
        for b in names:
            if a != b and holds[(a, b)] and holds[(b, a)]:
                adjacency[a].add(b)
                adjacency[b].add(a)
    seen: Set[str] = set()
    classes: List[Set[str]] = []
    for n in names:
        if n in seen:
            continue
        stack, component = [n], set()
        while stack:
            x = stack.pop()
            if x in component:
                continue
            component.add(x)
            stack.extend(adjacency[x] - component)
        seen |= component
        classes.append(component)
    return classes


@time_limited
def classify(tbox: TBox, concepts: Optional[Iterable[Concept]] = None) -> Classification:
    """Classify every named concept of ``tbox`` into a subsumption hierarchy.

    The vocabulary is every :class:`Atomic` name in a class expression ``tbox`` stores —
    the two sides of a concept inclusion, the filler of a domain axiom and of a range
    axiom, at any depth — so the two spellings of one axiom
    (``ObjectPropertyDomain(r C)`` and ``∃r.⊤ ⊑ C``) give the same hierarchy. It is
    extended with the names occurring in ``concepts`` when given — useful for a name of
    interest that never appears in an axiom (and so would otherwise be invisible, an
    isolated node with no parents/children/ancestors and a singleton equivalence class).

    Raises:
        ~unicode_logic_kit.dl.tableau.UnsupportedAxiomError:
            ``tbox`` carries an axiom KIND no in-house rule
            decides, exactly as ``subsumes`` would raise -- including for a
            TBox with ONE named concept, where the pair loop below never calls
            ``subsumes`` at all (its only ordered pair is ``(A, A)``, answered
            ``True`` without a tableau), so without the up-front guard that one
            shape returned a hierarchy for a knowledge base every other entry
            point refuses.
        ~unicode_logic_kit.dl.tableau.UnsupportedConceptError:
            a stored class expression (or one of
            ``concepts``) contains a value restriction (``HasValue``, a
            nominal in disguise) or a data restriction -- raised by the
            tableau's concept guard whatever the vocabulary's size.
    """
    # The axiom-level guard, once, before anything is decided -- the same call
    # concept_satisfiable/abox_consistent open with. A TBox with zero or one
    # named concept never reaches `subsumes`, so inheriting it was not enough.
    _reject_role_box(tbox, None)
    extra = list(concepts) if concepts is not None else []
    # The concept-level half of the same guard, over every class expression the
    # TBox stores and over the extra concepts. `subsumes` runs it per pair, but a
    # vocabulary of fewer than two names makes no such call, and a knowledge base
    # that every other entry point refuses (an OWL 2 built-in property name as a
    # restriction's role, a nominal in a domain filler, an axiom over an inverse
    # role that names no class at all) got a hierarchy here.
    _reject_inputs(tbox, None, extra)
    names: Set[str] = set()
    for expression in _tbox_class_expressions(tbox) + extra:
        names.update(_atomic_names(expression))
    ordered = sorted(names)

    # The O(n^2) reduction: decide sub/sup for every ordered pair with `subsumes`.
    holds = {}
    for a in ordered:
        for b in ordered:
            holds[(a, b)] = True if a == b else subsumes(Atomic(a), Atomic(b), tbox)

    classes = _equivalence_classes(ordered, holds)
    canon_of: Dict[str, str] = {}
    equivalents: Dict[str, FrozenSet[str]] = {}
    for component in classes:
        canon = min(component)
        equivalents[canon] = frozenset(component)
        for member in component:
            canon_of[member] = canon
    canon_names = sorted(equivalents)

    # Free byproduct: the un-reduced transitive closure, at the canonical-name level
    # (equivalence-class members all agree on what they subsume/are subsumed by, so one
    # representative pairwise lookup per class is enough).
    ancestors: Dict[str, Set[str]] = {c: set() for c in canon_names}
    for a in canon_names:
        for b in canon_names:
            if a != b and holds[(a, b)]:
                ancestors[a].add(b)

    # Transitive reduction (Hasse diagram): drop a -> b when some c also ancestor of a
    # already reaches b, i.e. a -> c -> b makes a -> b redundant.
    parents: Dict[str, FrozenSet[str]] = {}
    for a in canon_names:
        direct = set(ancestors[a])
        for c in ancestors[a]:
            direct -= ancestors[c]
        parents[a] = frozenset(direct)

    children: Dict[str, Set[str]] = {c: set() for c in canon_names}
    for a, ps in parents.items():
        for p in ps:
            children[p].add(a)

    return Classification(
        equivalents=equivalents,
        parents=parents,
        children={c: frozenset(s) for c, s in children.items()},
        ancestors={c: frozenset(s) for c, s in ancestors.items()},
    )
