"""From a flat list to a binary tree, and back.

The concept and formula nodes for ``⊓``, ``⊔``, ``∧`` and ``∨`` are binary, while a text
writes a chain of any length, and every operation on a tree (translating, printing,
comparing, hashing) goes as deep as the tree does. A left chain is as deep as the list is
long, so a union of 500 classes, which is not nested at all, was out of reach of functions
that only refuse deep NESTING. The folds here keep the depth logarithmic in the length.
"""

from typing import Any, Callable, List, Sequence, TypeVar

__all__ = ["FLAT_CHAIN_LIMIT", "balanced_fold", "fold_chain", "operands", "flat_operands"]

T = TypeVar("T")

#: The longest chain that is folded to the left. A longer one is folded balanced.
FLAT_CHAIN_LIMIT = 32


def balanced_fold(make: Callable[[T, T], T], items: Sequence[T]) -> T:
    """Fold a non-empty list into one tree of depth ``ceil(log2(len(items)))``: neighbours
    are paired, then the pairs, and so on, and the order of the items is kept."""
    level = list(items)
    while len(level) > 1:
        level = [make(level[i], level[i + 1]) if i + 1 < len(level) else level[i]
                 for i in range(0, len(level), 2)]
    return level[0]


def fold_chain(make: Callable[[T, T], T], items: Sequence[T]) -> T:
    """The tree a flat chain ``x1 op x2 op ... op xn`` is read as.

    Up to :data:`FLAT_CHAIN_LIMIT` items it is the left chain ``((x1 op x2) op x3) ...``;
    a longer list is folded balanced (:func:`balanced_fold`). Both are the same
    conjunction or union, and the shape is a function of the length alone, so that
    :func:`flat_operands` can tell which trees a flat text spells.
    """
    if len(items) > FLAT_CHAIN_LIMIT:
        return balanced_fold(make, items)
    tree = items[0]
    for item in items[1:]:
        tree = make(tree, item)
    return tree


def operands(node: Any, connective: type) -> List:
    """Every operand of the nested ``connective`` nodes at the top of ``node``, left to
    right: ``[a, b, c]`` for ``(a op b) op c`` and for ``a op (b op c)``, and ``[node]``
    when ``node`` is no such node."""
    found: List = []
    stack: List[Any] = [node]
    while stack:
        top = stack.pop()
        if isinstance(top, connective):
            pair: Any = top
            stack.extend((pair.right, pair.left))
        else:
            found.append(top)
    return found


def _same_tree(first, second, connective: type) -> bool:
    """True iff the two trees have the same ``connective`` nodes over the same operands
    (compared as objects, since both were taken from one tree)."""
    stack = [(first, second)]
    while stack:
        a, b = stack.pop()
        if a is b:
            continue
        if not (isinstance(a, connective) and isinstance(b, connective)):
            return False
        stack.append((a.right, b.right))    # type: ignore[attr-defined]
        stack.append((a.left, b.left))      # type: ignore[attr-defined]
    return True


def flat_operands(node, connective: type) -> List:
    """The operands a writer may print as ONE flat chain, such that :func:`fold_chain`
    over them is ``node`` again.

    They are all operands of the nested nodes when their fold is this very tree, and
    otherwise the left chain down to the longest one :func:`fold_chain` builds. An
    operand that is itself a ``connective`` node is one the writer has to parenthesise.
    """
    whole = operands(node, connective)
    if len(whole) > FLAT_CHAIN_LIMIT and _same_tree(
            fold_chain(connective, whole), node, connective):
        return whole
    chain: List = []
    rest = node
    while isinstance(rest, connective) and len(chain) < FLAT_CHAIN_LIMIT - 1:
        chain.append(rest.right)            # type: ignore[attr-defined]
        rest = rest.left                    # type: ignore[attr-defined]
    chain.append(rest)
    chain.reverse()
    return chain
