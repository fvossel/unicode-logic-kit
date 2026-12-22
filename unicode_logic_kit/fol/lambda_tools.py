"""Lambda elimination, single-step reduction, and well-formedness for the export pipeline.

Lambda terms (``Lambda`` / ``Application`` / ``LambdaVar``) cannot be exported to
Z3, Prover9, or TPTP, nor fed to the classical normal-form passes, because those
back-ends understand only first-order constructs. This module bridges the gap:

- ``has_lambdas``    — predicate: does any lambda construct occur anywhere?
- ``eliminate_lambdas`` — beta-eta normalize, fold residual applied predicates /
  functions back into ``Atom`` / ``Function`` calls, and verify the result is
  lambda-free (raising ``ValueError`` on a stuck / partially-applied term).
- ``beta_reduce_step`` — contract exactly ONE leftmost-outermost beta-redex.
- ``reduce_trace``    — the list of intermediate terms from the original to the
  beta-normal form, one ``beta_reduce_step`` apart (teaching / debugging aid).

All functions are purely functional: inputs are never mutated and every returned
node is freshly built.  ``eliminate_lambdas`` produces a node ready for
``to_fol`` / ``to_z3`` / ``to_prover9`` / ``to_tptp`` and the normal-form API.
"""

from dataclasses import fields, is_dataclass

from . import _hybrid_nodes, _modal_nodes
from ._hybrid_nodes import Nominal
from ._msfl_nodes import _name_world_children
from .nodes import (
    Node,
    Variable, Constant, Number, Function,
    Atom, SortedConstant, Measure, Cardinality, SortedCardinality,
    LambdaVar, Lambda, Application,
    substitute, beta_eta_normalize, ReductionLimitError,
)

# Every pass below goes through a node by its fields (walk / map_children / _collapse), and
# names only the lambda nodes themselves: a formula class it has never heard of is traversed
# like any other, never taken for a leaf.

#: The lambda constructs: what has_lambdas looks for and eliminate_lambdas gets rid of.
_LAMBDA_NODES = (Lambda, Application, LambdaVar)


# ---------------------------------------------------------------------------
# Lambda detection
# ---------------------------------------------------------------------------

def has_lambdas(node: Node) -> bool:
    """Return True iff any Lambda, Application, or LambdaVar occurs anywhere in node.

    Pure structural scan; the input is never mutated.
    """
    return _find_leftover(node) is not None


def _find_leftover(node: Node):
    """Return the first Lambda / Application / LambdaVar found (pre-order), or None."""
    return next((n for n in node.walk() if isinstance(n, _LAMBDA_NODES)), None)


# ---------------------------------------------------------------------------
# Applicative collapse (fold residual Applications back into Atom/Function calls)
# ---------------------------------------------------------------------------
#
# Beta-reduction can leave an Application whose head is an applied predicate or
# symbol rather than a Lambda, e.g. substituting the nullary predicate
# Atom('Q', []) for P in (λP. P(x))(Q) yields Application(Atom('Q', []), x).
# That is not a redex, but it is the curried spelling of the first-order call
# Q(x).  This pass un-curries such spines back into Atom / Function nodes so the
# result is lambda-free and exportable.  A spine whose head is a (free) LambdaVar
# is genuinely stuck and is left untouched for eliminate_lambdas to reject.

#: The fields of a node that hold no formula: the arguments of an atom or a function, the
#: terms of a measure, a bound variable, an agent, a nominal, the bound of a count. A child in
#: any other field stands where a formula is expected.
_TERM_FIELDS = frozenset({
    "args", "entity", "dimension", "variable", "agent", "group", "nominal", "n", "slashed",
    "param",
})

#: The classes whose nodes denote an individual or a number and never a truth value.
_TERM_NODES = (Variable, Constant, Number, SortedConstant, Function, Measure, Cardinality,
               SortedCardinality)


def _spine(node: Application):
    """Uncurry a left-nested Application into (head, [arg0, arg1, ...])."""
    args = []
    n: Node = node
    while isinstance(n, Application):
        args.append(n.arg)
        n = n.func
    args.reverse()
    return n, args


def _collapse(node: Node, formula_expected: bool = False) -> Node:
    """Recursively fold residual applied-predicate / applied-symbol spines.

    Returns a new node.  Application spines headed by an Atom (a predicate name)
    become Atom calls; spines headed by a first-order symbol (Constant / Variable
    / Function) become Function calls.  Spines headed by a Lambda or LambdaVar are
    rebuilt unchanged (the Lambda case cannot survive normalization; the LambdaVar
    case is the stuck term reported later).

    ``formula_expected`` says that ``node`` stands where only a formula can (under a
    connective, a quantifier, a modal operator). A Function call is a term, so a spine that
    would become one there is refused, and so is any other term: an individual used as a
    predicate is ill-typed, and no exporter could write the result.

    Raises:
        ValueError: a term stands where a formula is expected.
    """
    if isinstance(node, Application):
        head, args = _spine(node)
        head = _collapse(head)
        args = [_collapse(a) for a in args]
        if isinstance(head, Atom) and not head.args:
            # Applied predicate name: Q  ·  args  →  Q(args)
            return Atom(head.predicate, args)
        if isinstance(head, (Constant, Variable, Function)):
            # Applied first-order symbol: f  ·  args  →  f(args)
            existing = list(head.args) if isinstance(head, Function) else []
            collapsed: Node = Function(head.name, existing + args)
        else:
            # head is a Lambda or LambdaVar: rebuild the spine verbatim.
            collapsed = head
            for a in args:
                collapsed = Application(collapsed, a)
    elif is_dataclass(node):
        # Under a λ or in an application nothing is known about the place of a child.
        typed = not isinstance(node, _LAMBDA_NODES)
        values = {}
        for f in fields(node):
            value = getattr(node, f.name)
            formula = typed and f.name not in _TERM_FIELDS
            if isinstance(value, Node):
                value = _collapse(value, formula)
            elif isinstance(value, (list, tuple)):
                value = type(value)(
                    _collapse(v, formula) if isinstance(v, Node) else v for v in value)
            values[f.name] = value
        collapsed = type(node)(**values)
    else:
        collapsed = node
    if formula_expected and isinstance(collapsed, _TERM_NODES):
        raise ValueError(
            _individual_as_formula(type(collapsed).__name__, collapsed.to_unicode_str()))
    return collapsed


def _individual_as_formula(kind: str, text: str) -> str:
    return (f"eliminate_lambdas: the {kind} {text!r} denotes an individual, and it stands where a "
            "formula is expected: the lambda term applies or conjoins an individual as if it "
            "were a predicate or a proposition (a predicate name is upper-case: Human, not "
            "human)")


def _is_modal(node: Node) -> bool:
    """Whether ``node`` has an operator of the modal or hybrid languages."""
    return any(type(n).__module__ in (_modal_nodes.__name__, _hybrid_nodes.__name__)
               for n in node.walk())


# ---------------------------------------------------------------------------
# Lambda elimination
# ---------------------------------------------------------------------------

def eliminate_lambdas(node: Node) -> Node:
    """Return a lambda-free node ready for the FOL export / normal-form pipeline.

    The node is first beta-eta normalized, then residual applied-predicate and
    applied-symbol spines are folded back into Atom / Function calls.  If any
    Lambda, Application, or LambdaVar still remains (a partially applied or stuck
    term — e.g. a free higher-order variable applied to arguments), a ValueError
    naming the leftover construct is raised, and so it is when an individual would stand
    where a formula is expected ((λP. ¬P(x))(human)).

    Raises:
        ReductionLimitError: if normalization does not terminate within limits.
        ValueError: if the normalized node is not lambda-free, or is no formula because a
            term stands in the place of one.

    Returns:
        A lambda-free Node; the input is never mutated.
    """
    normalized = beta_eta_normalize(node)   # may raise ReductionLimitError
    if not _is_modal(node):
        # beta-reduction reads a bare name in the place of a formula as a nominal. That is a
        # formula of hybrid logic only: outside the modal languages it is an individual.
        named = next((n for n in normalized.walk() if isinstance(n, Nominal)), None)
        if named is not None:
            raise ValueError(_individual_as_formula("name", named.name))
    collapsed = _collapse(normalized)
    leftover = _find_leftover(collapsed)
    if leftover is not None:
        raise ValueError(
            f"eliminate_lambdas: term is not lambda-free after normalization; "
            f"leftover {type(leftover).__name__} "
            f"(a partially applied / stuck lambda term): {leftover}"
        )
    return collapsed


# ---------------------------------------------------------------------------
# Single-step (leftmost-outermost) beta-reduction
# ---------------------------------------------------------------------------

def beta_reduce_step(node: Node) -> tuple:
    """Contract the single leftmost-outermost beta-redex in node.

    Performs at most ONE contraction: it walks the term in normal order (the
    whole application before its sub-terms), and contracts the first
    Application(Lambda(p, body), arg) it meets via capture-avoiding substitute().

    Returns:
        (new_node, reduced) where reduced is True iff a redex was contracted.
        When reduced is False the node is already in beta-normal form and is
        returned unchanged (the same object).  The input is never mutated.
    """
    if isinstance(node, Application) and isinstance(node.func, Lambda):
        # The application itself is a redex, so it is the outermost one: it goes before any
        # redex inside the λ or the argument. Only this order reaches a normal form
        # whenever there is one.
        return substitute(node.func.body, node.func.param, node.arg), True

    done = False

    def visit(child: Node) -> Node:
        nonlocal done
        if done:
            return child
        child, done = beta_reduce_step(child)
        return child

    rebuilt = node.map_children(visit)      # the children from left to right
    return (_name_world_children(rebuilt), True) if done else (node, False)


# ---------------------------------------------------------------------------
# Reduction trace
# ---------------------------------------------------------------------------

def reduce_trace(node: Node, limit: int = 1000) -> list:
    """Return the leftmost-outermost reduction trace from node to beta-normal form.

    The result is [original, after step 1, after step 2, ...], each element one
    ``beta_reduce_step`` apart, ending once no redex remains.  A term already in
    beta-normal form yields a single-element list ``[node]``.

    Args:
        node: the term to reduce.
        limit: maximum number of reduction steps before giving up.

    Raises:
        ReductionLimitError: if more than ``limit`` steps are taken (the term is
            likely not normalizing under this strategy).

    Returns:
        A list of Node snapshots; the input is never mutated.
    """
    trace = [node]
    current = node
    for _ in range(limit):
        nxt, reduced = beta_reduce_step(current)
        if not reduced:
            return trace
        trace.append(nxt)
        current = nxt
    raise ReductionLimitError(
        f"reduce_trace exceeded {limit} steps; term may not be normalizing."
    )
