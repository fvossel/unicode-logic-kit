"""Which node classes a two-valued route reads, asked before its search starts.

The in-house searches (the tableau, resolution, the finite model finder, the QML embedding) signal
"I have no rule for this node" from wherever they first meet it, and each in its own way: a
``ValueError`` of the Tarski evaluator, a ``TypeError`` of the normal forms, a ``RuntimeError`` of
the relativisation. None of these is the caller's error or a failure of the backend; the formula is
outside the fragment, and the backend's answer to that is ``unknown`` / ``unsupported``. So the
adapters ask :func:`unread_reason` first, over the classes their route has a reading for.
"""

from typing import Iterable, Optional, Tuple

from ..fol import _hybrid_nodes, _modal_nodes
from ..fol._fol_nodes import NODE_CLASSES
from ..fol.nodes import (
    And, Atom, Cardinality, Constant, Contrast, Count, Function, Iff, Implies, Measure, Node, Not,
    Number, Or, Quantifier, SortedCardinality, SortedConstant, SortedCount, SortedQuantifier,
    Variable, Xor,
)

__all__ = ["CLASSICAL", "MODAL", "unread_reason", "contrast_as_conjunction"]

#: The classes with a two-valued first-order reading. (A route may still refuse one of them by
#: name in its own words, as the clausal routes refuse a cardinality.)
CLASSICAL: Tuple[type, ...] = (
    Variable, Constant, Number, Function, Measure, SortedConstant, Cardinality, SortedCardinality,
    Atom, Not, And, Or, Xor, Implies, Iff, Contrast, Quantifier, Count, SortedQuantifier, SortedCount,
)

#: :data:`CLASSICAL` and every operator over worlds: what a route reads that translates or refuses
#: the modal, temporal, epistemic and hybrid operators itself.
MODAL: Tuple[type, ...] = CLASSICAL + tuple(
    cls for cls in NODE_CLASSES.values()
    if cls.__module__ in (_modal_nodes.__name__, _hybrid_nodes.__name__))


def unread_reason(route: str, formulas: Iterable[Node], read: Tuple[type, ...]) -> Optional[str]:
    """Why ``route`` cannot read ``formulas``: the first node outside ``read``, or ``None``."""
    for formula in formulas:
        for node in formula.walk():
            if not isinstance(node, read):
                return (f"{route}: the node {type(node).__name__} is outside the fragment this route "
                        f"reads: it is no connective, quantifier or term of classical first-order logic"
                        f"{' or of a modal logic' if read is MODAL else ''}, and this route has no "
                        f"rule for it.")
    return None


def contrast_as_conjunction(node: Node) -> Node:
    """``node`` with every ``A Ⓒ B`` written as ``A ∧ B``, which is what it says truth-functionally."""
    if not any(isinstance(n, Contrast) for n in node.walk()):
        return node
    node = node.map_children(contrast_as_conjunction)
    return And(node.left, node.right) if isinstance(node, Contrast) else node
