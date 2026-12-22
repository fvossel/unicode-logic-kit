"""Non-monotonic reasoning — minimal-model entailment (predicate circumscription).

Classical entailment is *monotonic*: adding premises never retracts a conclusion.
Common-sense reasoning is not — "Tweety is a bird" lets you conclude "Tweety flies"
until you learn "Tweety is a penguin". **Circumscription** (McCarthy) captures this by
believing only what holds in the **minimal** models of a theory: those that make the
*circumscribed* predicates as small (false of as many things) as possible.

``Γ ⊨_circ φ`` (circumscribing the predicates in ``circumscribed``) holds iff ``φ`` is
true in every model of ``Γ`` that is ≤-minimal — where ``M ≤ M'`` means ``M`` and ``M'``
share a domain, constants, functions and the *non-circumscribed* (fixed) predicates,
and every circumscribed predicate's extension in ``M`` is a subset of its extension in
``M'``. With ``circumscribed=None`` *all* predicates are minimised (closed-world-style
minimal-model semantics), so e.g. ``∅ ⊨_circ ¬P(a)``.

The search reuses the finite model finder, so it is **bounded** (domains up to
``max_size``): ``True`` is minimal-model entailment over models within the bound, not a
proof over all (possibly infinite) models. Every domain size up to ``max_size`` is
searched, or the search raises
:class:`~unicode_logic_kit.semantics.secondorder.CandidateBoundExceeded`: a size with more
than ``max_candidates`` interpretations is never left out, since "no minimal model there"
would be said about models nobody looked at. The relation is genuinely non-monotonic —
adding premises can flip a ``True`` to ``False``.

**Sorts.** A many-sorted premise is read as everywhere in the kit: a sort ``S`` is a non-empty
subset of the one domain and the same symbol as the unary predicate ``S``. So a sort is a
predicate that can be circumscribed (and is, by default, like every other predicate), its
smallest extensions being the smallest NON-EMPTY ones.

**A free variable is a parameter.** It names ONE unknown element, the same in every premise
and in the conclusion; it is replaced, in all the formulas of a call together, by a constant
of its own name (:func:`~unicode_logic_kit.fol._free_parameters.parameterize`), and a constant
is part of the fixed part two models must share to be compared. A premise is never closed
universally: ``P(x) ⊨_circ P(alpha)`` fails (the minimal models make ``P`` true of ``x``
alone, and ``alpha`` may be another element), while ``∀x P(x) ⊨_circ P(alpha)`` holds. A
free variable that has the spelling of a constant of the problem is refused
(``NotImplementedError``): a structure holds one entry per name.

**Second-order circumscription axiom.** :func:`circumscription_formula` builds McCarthy's
textbook SO sentence for the same ``Γ ⊨_circ φ`` relation — ``T(P) ∧ ∀P'((T(P') ∧ P'⊆P) →
P⊆P')`` — so it can be checked (or exported to Isabelle/THF via
:mod:`unicode_logic_kit.hol.secondorder`) with the finite second-order evaluator
:mod:`unicode_logic_kit.semantics.secondorder` instead of the bounded model search above; the
two are cross-checked against each other in the test suite.

Public API: :func:`minimal_models`, :func:`minimal_entails`, :func:`circumscription_formula`,
:func:`circumscription_entails_so`.
"""

from typing import Dict, Iterable, Iterator, List, Optional, Set, Tuple, Union

from ..fol._free_parameters import parameterize
from ..fol._identifiers import fresh_variables
from ..fol._msfl_nodes import sort_axioms, to_fol
from ..fol.nodes import (
    Node, Atom, And, Implies, PredicateTerm, Quantifier, Variable, SecondOrderQuantifier,
)
from .secondorder import _bound_exceeded, check_higher_order_formula
from .tarski import Structure, models, _refuse_cardinality_as_individual
from .modelfinder import (
    _Signature, _canonical_candidate_count, _canonical_interpretations, _candidate_count,
    _interpretations, _sorted_interpretations, MAX_CANDIDATES,
)
from .._deadline import time_limited

#: A circumscribed-predicate spec: either a bare name (arity inferred from the
#: premises) or an explicit ``(name, arity)`` pair (needed when the predicate is
#: never applied in the premises, e.g. with empty premises).
CircSpec = Union[str, Tuple[str, int]]


def _circumscribed_keys(circumscribed: Optional[Iterable[CircSpec]],
                        pred_sig: Iterable[Tuple[str, int]]) -> Set[Tuple[str, int]]:
    """The ``(name, arity)`` pairs of ``pred_sig`` that are minimised.

    A predicate is its name together with its arity. A bare name stands for every predicate
    of that name, an explicit pair for that one, and ``None`` for all of ``pred_sig``.
    """
    if circumscribed is None:
        return set(pred_sig)
    wanted = set(circumscribed)
    return {(name, arity) for name, arity in pred_sig
            if name in wanted or (name, arity) in wanted}


def _func_key(functions) -> tuple:
    """A hashable key for a function interpretation."""
    return tuple(sorted((sig, tuple(sorted(table.items())))
                        for sig, table in functions.items()))


def _fixed_key(constants, functions, predicates, pred_sig, circ) -> tuple:
    """The 'fixed part' (everything not minimised) two comparable models must share."""
    fixed_preds = tuple(
        (name, ar, frozenset(predicates.get((name, ar), frozenset())))
        for (name, ar) in pred_sig if (name, ar) not in circ)
    return (tuple(sorted(constants.items())), _func_key(functions), fixed_preds)


def _circ_profile(predicates, pred_sig, circ) -> dict:
    """The extensions of the circumscribed predicates (what minimality compares)."""
    return {(name, ar): frozenset(predicates.get((name, ar), frozenset()))
            for (name, ar) in pred_sig if (name, ar) in circ}


def _strictly_below(prof_a: dict, prof_b: dict) -> bool:
    """True iff ``prof_a`` ≤ ``prof_b`` componentwise with at least one strict ⊂."""
    if any(not (prof_a[k] <= prof_b[k]) for k in prof_a):
        return False
    return any(prof_a[k] < prof_b[k] for k in prof_a)


def _minimal_models(sentences: List[Node], sig: "_Signature",
                    circumscribed: Optional[Iterable[CircSpec]], max_size: int,
                    max_candidates: int, where: str,
                    canonical: bool) -> Iterator[Structure]:
    """Yield the minimal models of ``sentences``, size by size.

    A size is searched completely, or :class:`CandidateBoundExceeded` is raised on reaching it
    (``where`` names the caller): what was yielded before is complete for the smaller sizes.
    ``canonical`` enumerates one constant assignment per isomorphism class
    (:func:`~unicode_logic_kit.semantics.modelfinder._canonical_interpretations`): the models
    that are compared share their constants, so every class of minimal models keeps a member,
    which is all a question about truth in them needs.
    """
    # A sort is the unary predicate of its name.
    pred_sig = sorted(sig.predicates | {(name, 1) for name in sig.sorts})
    circ = _circumscribed_keys(circumscribed, pred_sig)
    canonical = canonical and not sig.sorts
    for k in range(1, max_size + 1):
        count = _canonical_candidate_count(sig, k) if canonical else _candidate_count(sig, k)
        if count > max_candidates:
            raise _bound_exceeded(where, sig, k, count, max_candidates)
        domain = tuple(range(k))
        if sig.sorts:
            candidates = _sorted_interpretations(sig, domain)
        else:
            enumerate_ = _canonical_interpretations if canonical else _interpretations
            candidates = ((*parts, {}) for parts in enumerate_(sig, domain))
        # Group by fixed part; keep the circ-minimal models of each group.
        groups: Dict[tuple, List[Tuple[Structure, dict]]] = {}
        for constants, functions, predicates, sorts in candidates:
            structure = Structure(domain, constants=constants, functions=functions,
                                  predicates=predicates, sorts=sorts)
            if all(models(s, structure) for s in sentences):
                extensions = {key: structure.extension(*key) for key in pred_sig}
                key = _fixed_key(constants, functions, extensions, pred_sig, circ)
                groups.setdefault(key, []).append(
                    (structure, _circ_profile(extensions, pred_sig, circ)))
        for group in groups.values():
            for structure, profile in group:
                if not any(_strictly_below(other, profile)
                           for other_structure, other in group
                           if other_structure is not structure):
                    yield structure


@time_limited
def minimal_models(premises, circumscribed: Optional[set] = None,
                   max_size: int = 4,
                   max_candidates: int = MAX_CANDIDATES,
                   extra_signature=()) -> List[Structure]:
    """Return the ≤-minimal finite models of ``premises`` up to ``max_size`` (bounded).

    ``circumscribed`` names the predicates to minimise (default: every predicate, a sort
    included); an entry is a name, or a ``(name, arity)`` pair where one name is used at
    two arities.
    Models are compared only within a shared domain and fixed part, so the result is
    the union of the minimal models found at each domain size. ``extra_signature`` adds
    formulas whose symbols the models must interpret without being constrained by them
    (so a goal's constants/predicates are total in every enumerated model).

    A free variable of ``premises`` and ``extra_signature`` is a parameter shared by all of
    them (see the module docstring): a constant of its own name that every model
    interprets, and that two models must interpret alike to be compared.

    Raises:
        ~unicode_logic_kit.semantics.secondorder.CandidateBoundExceeded:
            a domain size up to ``max_size`` has more than ``max_candidates`` candidate
            interpretations. It is not skipped: lower ``max_size`` to ask about the smaller
            sizes only, or raise ``max_candidates``.
        NotImplementedError: a free variable has the spelling of a constant of the
            formulas, or a cardinality term ``|{v : φ}|`` is not an operand of a comparison
            with a number (see :func:`~unicode_logic_kit.semantics.tarski.satisfies`).
    """
    premises = list(premises)
    closed, _ = parameterize(premises + list(extra_signature), after_variables=True)
    _refuse_cardinality_as_individual(closed, "semantics.nonmonotonic")
    sentences = closed[:len(premises)]
    sig = _Signature()
    for s in closed:
        sig.scan(s)
    return list(_minimal_models(sentences, sig, circumscribed, max_size, max_candidates,
                                "minimal_models", canonical=False))


@time_limited
def minimal_entails(premises, conclusion: Node, circumscribed: Optional[set] = None,
                    max_size: int = 4, max_candidates: int = MAX_CANDIDATES) -> bool:
    """Return whether ``premises`` circumscriptively entail ``conclusion`` (bounded).

    ``True`` iff ``conclusion`` holds in *every* minimal model of ``premises`` over a domain of
    size ``1 .. max_size`` (see :func:`minimal_models`): each of these sizes was searched, so
    an empty list of models means that the premises have none there. ``False`` rests on a
    minimal model in which ``conclusion`` fails, whatever the larger sizes hold.
    Non-monotonic: strengthening ``premises`` can
    turn a ``True`` into a ``False``. A free variable is a parameter shared by the premises
    and the conclusion (see the module docstring): the conclusion is evaluated with each
    model's own element for it, so ``P(x)`` circumscribing ``P`` does not entail ``P(alpha)``.

    Raises:
        ~unicode_logic_kit.semantics.secondorder.CandidateBoundExceeded:
            a domain size up to ``max_size`` has more than ``max_candidates`` candidate
            interpretations and no smaller size refutes the entailment.
        NotImplementedError: a free variable has the spelling of a constant of the
            formulas.
    """
    premises = list(premises)
    closed, _ = parameterize(premises + [conclusion], after_variables=True)
    _refuse_cardinality_as_individual(closed, "semantics.nonmonotonic")
    goal = closed[-1]
    sig = _Signature()
    for s in closed:
        sig.scan(s)
    return all(models(goal, structure)
               for structure in _minimal_models(closed[:-1], sig, circumscribed, max_size,
                                                max_candidates, "minimal_entails",
                                                canonical=True))


# ---------------------------------------------------------------------------
# Second-order circumscription axiom (McCarthy's textbook SO formula).
# ---------------------------------------------------------------------------
#
# T(P) ∧ ∀P'((T(P') ∧ P'⊆P) → P⊆P'): T holds of P, and no relation P' that is a
# PROPER subset of P (in a model that otherwise agrees on the domain, constants,
# functions, and every FIXED — non-circumscribed — predicate, since those occur
# as the SAME free symbol in both T(P) and T(P') and so are literally the same
# extension in any one structure the SO evaluator checks) also satisfies T. This
# is exactly what minimal_models compares within one ``_fixed_key`` group at one
# domain size, which is why the two are cross-checked against each other below.
#
# Predicate substitution T(P) -> T(P') is just a global RENAME of the predicate
# symbol P to a fresh P' (same arity, so no comprehension/lambda machinery is
# needed). The symbol is the name TOGETHER WITH the arity: P/1 and P/2 are two
# predicates, and renaming both would leave an occurrence of the primed name that no
# quantifier binds at that arity (_replace_predicate). A sort is an occurrence of the
# symbol too, so a theory with a circumscribed sort is written with its guards first.

def _pred_arity(sentences: List[Node], name: str) -> Optional[int]:
    """Infer ``name``'s arity from its applications in ``sentences`` (or ``None``).

    Raises ValueError if ``name`` is applied at more than one arity (an
    ill-formed signature for a single circumscribed predicate).
    """
    sig = _Signature()
    for s in sentences:
        sig.scan(s)
    arities = {ar for (nm, ar) in sig.predicates if nm == name}
    if name in sig.sorts:
        arities.add(1)
    if len(arities) > 1:
        raise ValueError(
            f"circumscription_formula: predicate {name!r} occurs at conflicting "
            f"arities {sorted(arities)} in the premises."
        )
    return next(iter(arities), None)


def _replace_predicate(node: Node, name: str, arity: int, fresh: str) -> Node:
    """``node`` with every free occurrence of the predicate ``name/arity`` written ``fresh``.

    ``fresh`` occurs nowhere in ``node``, so nothing can capture it. An occurrence inside a
    second-order quantifier over ``name`` is that quantifier's variable and stays.

    Raises:
        NotImplementedError: ``name`` stands as the argument of a predicate, where its arity
            is not written and the replacement would be a guess.
    """
    if isinstance(node, SecondOrderQuantifier) and node.predicate == name:
        return node
    if isinstance(node, PredicateTerm) and node.name == name:
        raise NotImplementedError(
            f"circumscription_formula: the circumscribed predicate {name!r} is an argument of "
            "a predicate in `premises` (a third-order formula); the axiom is built for a "
            "predicate that is applied to individuals.")
    replaced = node.map_children(lambda child: _replace_predicate(child, name, arity, fresh))
    if isinstance(replaced, Atom) and replaced.predicate == name and len(replaced.args) == arity:
        return Atom(fresh, replaced.args)
    return replaced


def _subset_formula(sub_name: str, sup_name: str, arity: int) -> Node:
    """Build ``sub ⊆ sup``: ``∀x̄ (sub(x̄) → sup(x̄))``, or a bare Implies at arity 0."""
    if arity == 0:
        return Implies(Atom(sub_name, ()), Atom(sup_name, ()))
    # The formula is closed, so its names need no more than to be names the parser reads back.
    xs = tuple(Variable(name) for name in fresh_variables(arity, letter="x"))
    body = Implies(Atom(sub_name, xs), Atom(sup_name, xs))
    return _forall_chain_circ(xs, body)


def _forall_chain_circ(xs, body: Node) -> Node:
    """Fold ``∀x1 ∀x2 … body`` over ``xs`` (local helper, mirrors modelfinder's style)."""
    result = body
    for x in reversed(xs):
        result = Quantifier("∀", x, result)
    return result


def _conjoin_all(sentences: List[Node]) -> Optional[Node]:
    """Left-fold ``sentences`` into a binary And-tree, or ``None`` if the list is empty."""
    if not sentences:
        return None
    result = sentences[0]
    for s in sentences[1:]:
        result = And(result, s)
    return result


def circumscription_formula(premises, circumscribed: Iterable[CircSpec], varied: tuple = ()) -> Node:
    """Build the second-order circumscription axiom for ``premises`` w.r.t. ``circumscribed``.

    ``T(P̄) ∧ ∀P̄'((T(P̄') ∧ P̄'⊆P̄) → P̄⊆P̄')`` — ``T`` is the conjunction of the
    ``premises``, in which a free variable is a PARAMETER (a constant of its own name,
    the same in every premise; the premises are never closed universally);
    ``P̄`` are the ``circumscribed`` predicates
    (one or more), each replaced by a FRESH predicate ``P'`` inside a second copy
    of ``T``, with that ``P'`` bound by a second-order quantifier — **universal**
    (``∀P'``), since the axiom says NO strictly-smaller ``P'`` also satisfies
    ``T``. Every OTHER
    predicate is FIXED automatically: it occurs as the same free symbol in both
    copies of ``T``, so it denotes the same extension in any one structure a
    second-order evaluator checks — no extra bookkeeping is needed for the
    "everything else fixed" reading.

    ``circumscribed`` is a non-empty iterable of predicate specs: a bare name
    (its arity is inferred from an application in ``premises``) or an explicit
    ``(name, arity)`` pair (needed when the predicate is never applied in
    ``premises`` — e.g. empty premises; see :func:`circumscription_entails_so`,
    which also scans the conclusion for the arity — and when a name is used at two
    arities: these are two predicates, and the pair says which one is minimised while
    the other stays fixed).

    A sort is the unary predicate of its name, so it can be circumscribed too. The
    premises are then written with the guards the sort stands for (``∃x:S φ`` as
    ``∃x (S(x) ∧ φ)``) together with what makes ``S`` a sort (it is not empty, and
    a sorted constant ``c:S`` lies in it), so that both copies of ``T`` speak about their
    own extension everywhere.

    Only ``varied=()`` (the default) is implemented: every non-circumscribed
    predicate is FIXED. Passing a non-empty ``varied`` (letting some predicates
    float freely — neither minimised nor held fixed) raises ``NotImplementedError``;
    that reading needs a second family of second-order-quantified predicates kept
    OUTSIDE the ``⊆`` comparison, which this builder does not construct.

    Raises:
        NotImplementedError: for a non-empty ``varied``.
        ValueError: if ``circumscribed`` is empty, or a bare name's arity cannot
            be inferred (never applied in ``premises``), or a bare name is
            applied at conflicting arities in ``premises``.
        NotImplementedError: also when a free variable has the spelling of a constant
            of ``premises`` (a structure holds one entry per name).
    """
    if tuple(varied):
        raise NotImplementedError(
            "circumscription_formula: only the simple reading — every predicate "
            "NOT circumscribed is FIXED — is implemented; a non-empty `varied` "
            "(letting some predicates float freely, neither minimised nor held "
            "fixed) needs a second family of second-order-quantified predicates "
            "kept OUTSIDE the P'⊆P / P⊆P' comparison, which this builder does "
            "not construct. Pass varied=() (the default)."
        )
    sentences, _ = parameterize(list(premises), after_variables=True)
    return _circumscription_axiom(sentences, circumscribed, sentences)


def _circumscription_axiom(sentences: List[Node], circumscribed: Iterable[CircSpec],
                           problem: List[Node]) -> Node:
    """The axiom of :func:`circumscription_formula` for closed ``sentences``.

    ``problem`` holds every sentence of the question, the conclusion of an entailment
    included: a sort that only the conclusion uses is a sort of the whole problem, never
    empty, and a circumscribed one is minimised among its non-empty extensions.
    """
    from ..atp.sequent import _all_pred_names, _fresh_pred_name

    circ_list = sorted(circumscribed, key=lambda e: e if isinstance(e, tuple) else (e, -1))
    if not circ_list:
        raise ValueError("circumscription_formula: `circumscribed` must name at least one predicate.")

    resolved: List[Tuple[str, int]] = []
    for entry in circ_list:
        if isinstance(entry, tuple):
            name, arity = entry
        else:
            name = entry
            arity = _pred_arity(sentences, name)
            if arity is None:
                raise ValueError(
                    f"circumscription_formula: cannot infer the arity of "
                    f"circumscribed predicate {name!r} — it is never applied in "
                    "`premises`. Pass an explicit (name, arity) pair in "
                    "`circumscribed`, or build the axiom via "
                    "circumscription_entails_so(premises, circumscribed, "
                    "conclusion), which also scans the conclusion for the arity."
                )
        if (name, arity) not in resolved:
            resolved.append((name, arity))

    sorts = _Signature()
    for s in problem:
        sorts.scan(s)
    if any(arity == 1 and name in sorts.sorts for name, arity in resolved):
        for s in problem:
            check_higher_order_formula(s, "circumscription_formula")
        sentences = [to_fol(s) for s in sentences] + list(sort_axioms(*problem))

    avoid = {name for name, _ in resolved}
    for s in sentences:
        avoid |= _all_pred_names(s)

    primed: Dict[Tuple[str, int], str] = {}
    for name, arity in resolved:
        p2 = _fresh_pred_name(name, avoid)
        avoid.add(p2)
        primed[(name, arity)] = p2

    conj = _conjoin_all(sentences)
    conj_primed = conj
    if conj_primed is not None:
        for name, arity in resolved:
            conj_primed = _replace_predicate(conj_primed, name, arity, primed[(name, arity)])

    le_primed_orig = _conjoin_all([_subset_formula(primed[n, ar], n, ar) for n, ar in resolved])
    le_orig_primed = _conjoin_all([_subset_formula(n, primed[n, ar], ar) for n, ar in resolved])

    antecedent = le_primed_orig if conj_primed is None else And(conj_primed, le_primed_orig)
    minimality = Implies(antecedent, le_orig_primed)

    quantified = minimality
    for name, arity in resolved:
        quantified = SecondOrderQuantifier("∀", primed[(name, arity)], arity, quantified)

    return quantified if conj is None else And(conj, quantified)


def circumscription_entails_so(premises, circumscribed: Iterable[CircSpec], conclusion: Node) -> Node:
    """Build ``circumscription_formula(premises, circumscribed) → conclusion`` (a closed sentence).

    The caller decides validity — e.g. with
    :func:`unicode_logic_kit.semantics.secondorder.so_is_valid_finite` (bounded, but
    the natural finite oracle for a second-order sentence) — or exports the
    result with :mod:`unicode_logic_kit.hol.secondorder`. This function only BUILDS
    the implication node; it never evaluates it.

    Unlike :func:`circumscription_formula`, a bare predicate name in
    ``circumscribed`` has its arity inferred from BOTH ``premises`` and
    ``conclusion`` — so e.g. ``circumscription_entails_so([], {"P"}, ¬P(b))``
    (empty premises, ``P``'s arity known only from the conclusion) works.

    A free variable is a PARAMETER shared by the premises and the conclusion: it is
    replaced, in all of them together, by a constant of its own name before the axiom
    is built, so the sentence is closed and says what ``minimal_entails`` decides
    (``P(x)`` circumscribing ``P`` does not entail ``P(alpha)``).

    Raises:
        ValueError: a bare predicate name is never applied in the premises or the
            conclusion.
        NotImplementedError: a free variable has the spelling of a constant of the
            formulas.
    """
    premises = list(premises)
    parameterized, _ = parameterize(premises + [conclusion], after_variables=True)
    sentences, closed_conclusion = parameterized[:-1], parameterized[-1]

    resolved_circumscribed: List[Tuple[str, int]] = []
    for entry in circumscribed:
        if isinstance(entry, tuple):
            resolved_circumscribed.append(entry)
            continue
        arity = _pred_arity(sentences + [closed_conclusion], entry)
        if arity is None:
            raise ValueError(
                f"circumscription_entails_so: predicate {entry!r} is never "
                "applied in the premises or the conclusion, so its arity "
                "cannot be inferred."
            )
        resolved_circumscribed.append((entry, arity))

    axiom = _circumscription_axiom(sentences, resolved_circumscribed,
                                   sentences + [closed_conclusion])
    return Implies(axiom, closed_conclusion)
