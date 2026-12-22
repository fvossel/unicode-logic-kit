"""Analytic (semantic) tableaux — a refutation method that also yields countermodels.

A tableau decomposes a set of formulas with the standard signed-free rules: the
*α* (non-branching) rules break a conjunctive formula into its parts, the *β*
(branching) rules split a disjunctive one, the *δ* rule witnesses an existential with
a fresh constant, and the *γ* rule instantiates a universal at the available terms. A
branch **closes** when it contains both ``φ`` and ``¬φ`` (or ``⊥``); the set is jointly
**unsatisfiable** iff *every* branch closes. ``a ≠ b`` is the other spelling of
``¬(a = b)``, so it closes a branch with ``a = b``. An *open* saturated branch is, by
contrast, a model — so a failed refutation hands back a countermodel for free.

The refutation has no rule for identity beyond that (no reflexivity, no replacement of
equals), so an unsatisfiable set with ``=`` in it can leave a branch open. A branch is a
model only when nothing more can be said against it, and :func:`tableau_model` checks what
the rules do not: that the literals agree with a real identity (their congruence closure),
and that no bound kept a universal from an instance.

The truth constants ``$true`` and ``$false`` (``⊤`` and ``⊥`` in the unicode syntax)
are constants, not letters: a branch that holds ``$false`` or ``¬$true`` closes on
its own, and ``$true`` and ``¬$false`` hold in every interpretation, so they are
dropped (they neither close a branch nor appear in the model an open branch gives).

This gives a fourth proof method alongside resolution, Fitch, and the sequent
calculus: ``is_valid_tableau(φ)`` builds a tableau for ``¬φ`` (valid iff it closes),
and ``tableau_model`` returns the open branch's literals as a satisfying assignment.

Propositional tableaux are decidable and complete; the first-order rules are run under
a step bound (``γ``-instantiation is only semi-decidable), so — like the resolution
prover — a non-closing first-order tableau within the bound is reported as "open"
without claiming satisfiability. The bounds are the step budget (``max_steps`` rule
applications and closure tests in all, so no branch can be longer than that), the
per-branch term pool (``max_terms``) and an optional wall-clock ``timeout``. The search
is a loop over an explicit stack of pending branches, so the LENGTH of a branch does not
depend on the interpreter's recursion limit: a branch of any length up to ``max_steps`` is
searched. The NESTING of a formula does: the helpers that walk a formula (substitution of a
witness, the collection of its terms, hashing) recurse once per level, so a formula nested
deeper than they can walk within the interpreter's recursion limit (hundreds of levels)
ends the search like a bound: "no closed tableau", never a :class:`RecursionError` and never
a claim of satisfiability (:func:`nesting_depth` measures it).

Many-sorted input is searched through its guard image: ``∀x:S φ`` is ``∀x (S(x) → φ)``,
and the facts that reading needs (no sort is empty, a sorted constant ``c:S`` lies in
``S``) join the formulas as further members of the refuted set — see :func:`tableau_closed`.

Public API: :func:`tableau_closed`, :func:`is_valid_tableau`, :func:`prove_tableau`,
:func:`tableau_model`, and — for a recorded, independently-checkable proof object —
:func:`prove_tableau_detailed` / :class:`TableauProof` (checked by
:mod:`unicode_logic_kit.atp.tableau_check`).
"""

import time
from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Tuple, TypeGuard

from ..fol._atom_keys import AtomKeys
from ..fol._identifiers import symbol_names
from ..fol._msfl_nodes import key_text
from ..fol.nodes import (
    Node, Atom, Not, And, Or, Xor, Implies, Iff, Quantifier, Variable, Constant,
    Contrast, Count, Cardinality,
    SortedQuantifier, SortedConstant, SortedCount, SortedCardinality, to_fol, sort_axioms,
)
from ..fol._truth_constants import is_true_constant, is_false_constant
from .fitch import (
    FALSUM, is_falsum, closed_terms, _is_term, _subst_var, _q_kind, _free_vars, _term_rank,
)


def _neg(f: Node) -> Node:
    """Return the complementary formula of ``f`` (``¬φ`` ↔ ``φ``)."""
    return f.formula if isinstance(f, Not) else Not(f)


_OTHER_SPELLING = {"=": "≠", "≠": "="}


def _is_identity(atom: Node) -> TypeGuard[Atom]:
    """True iff ``atom`` is ``s = t`` or ``s ≠ t``."""
    return isinstance(atom, Atom) and atom.predicate in _OTHER_SPELLING and len(atom.args) == 2


def _complement_on(f: Node, lits: frozenset) -> Optional[Node]:
    """The literal of ``lits`` that contradicts the literal ``f``, or None.

    ``¬f`` as it is written, and for an identity its other spelling too: ``a = b`` is
    contradicted by ``¬(a = b)`` and by ``a ≠ b``, which is the same statement.
    """
    if _neg(f) in lits:
        return _neg(f)
    atom = f.formula if isinstance(f, Not) else f
    if _is_identity(atom):
        other = Atom(_OTHER_SPELLING[atom.predicate], atom.args)
        contrary = Not(other) if isinstance(f, Not) else other
        if contrary in lits:
            return contrary
    return None


def _any_modal(formulas) -> bool:
    """True iff any formula carries a modal/temporal/epistemic/deontic operator.

    Such formulas have no classical tableau rule; they are routed to the labelled
    modal tableau (:mod:`unicode_logic_kit.atp.modal_tableau`) instead of raising.
    """
    from .modal_tableau import has_modal
    return any(has_modal(f) for f in formulas)


def _reject_exotic(formulas, entry: str) -> None:
    """Reject non-classical node families with a pointer at the right tool.

    Without this pre-dispatch check these nodes surfaced as a bare
    ``ValueError: tableau: no rule for X`` from deep inside the rule dispatcher —
    the same class of gap the modal routing above already closes. Each family has
    its own decision procedure; none has a sound classical tableau rule.
    """
    from ..fol._linear_nodes import Tensor, With, OPlus, LinearImplies, OfCourse, One
    from ..fol._lambek_nodes import Product, Under, Over
    from ..fol._team_nodes import Dependence, SlashedExists
    from ..fol._so_nodes import SecondOrderQuantifier
    from ..semantics._modal_reject import FUZZY_TYPES
    hints = (
        ((Tensor, With, OPlus, LinearImplies, OfCourse, One),
         "a linear-logic (ILL) connective; decide derivability with "
         "atp.linear.ill_prove / ill_derivable"),
        ((Product, Under, Over),
         "a Lambek-calculus connective; decide derivability with "
         "atp.lambek.lambek_prove / lambek_derivable"),
        ((Dependence, SlashedExists),
         "team-semantic (dependence/IF logic); evaluate with team_satisfies / "
         "team_models"),
        ((SecondOrderQuantifier,),
         "second-order; use the sequent calculus's SO rules, satisfies_so, or "
         "hol.secondorder"),
        (FUZZY_TYPES,
         "a Łukasiewicz connective; evaluate with semantics.fuzzy.evaluate or "
         "decide with atp.z3_fuzzy.fuzzy_is_valid"),
        ((SortedCardinality,),
         "a many-sorted set-cardinality term, which is second-order; evaluate it "
         "with semantics.tarski.satisfies / the finite model finder, or export to "
         "HOL via hol.secondorder"),
    )
    for f in formulas:
        for sub in f.walk():
            for types, hint in hints:
                if isinstance(sub, types):
                    raise NotImplementedError(
                        f"{entry}: {type(sub).__name__} is {hint}. No sound "
                        "classical proof rule exists for it here.")


def _extend_pool(pool: Tuple[Node, ...], terms: Iterable[Node], cap: int) -> Tuple[Node, ...]:
    """``pool`` with the new ones of ``terms`` appended in their order, up to ``cap`` terms."""
    result = list(pool)
    for t in terms:
        if len(result) >= cap:
            break
        if t not in result:
            result.append(t)
    return tuple(result)


def _terms_of(formula: Node, existing: Tuple[Node, ...], cap: int) -> Tuple[Node, ...]:
    """Return ``existing`` extended with ``formula``'s closed terms, capped at ``cap``.

    A free variable of ``formula`` is a parameter, so it and the terms over it count as
    closed (:func:`~unicode_logic_kit.atp.fitch.closed_terms`)."""
    if len(existing) >= cap:
        return existing
    # The order is by the bare names of the constants (key_text), so that the quotes of a
    # quoted constant play no part in which term is tried first.
    return _extend_pool(existing, sorted(closed_terms(formula),
                                         key=lambda t: (_term_rank(t), key_text(t))), cap)


def _is_literal(f: Node) -> bool:
    """True iff ``f`` is an atom, a negated atom, or ⊥ (no rule applies)."""
    if is_falsum(f):
        return True
    if isinstance(f, Atom):
        return True
    if isinstance(f, Not) and isinstance(f.formula, Atom):
        return True
    return False


def _closes_alone(f: Node) -> bool:
    """True iff the literal ``f`` closes its branch with no partner: ⊥, the truth
    constant ``$false`` (``is_falsum`` reads both), or ``¬$true``."""
    return is_falsum(f) or (isinstance(f, Not) and is_true_constant(f.formula))


def _holds_always(f: Node) -> bool:
    """True iff the literal ``f`` holds in every interpretation and so adds nothing
    to a branch: the truth constant ``$true`` or ``¬$false``. It is dropped, never
    recorded as a literal (so it can neither close a branch nor appear in a model)."""
    return is_true_constant(f) or (isinstance(f, Not) and is_false_constant(f.formula))


class _Ctx:
    """Search context: a step budget, a wall-clock deadline, a fresh-constant source
    and a term-pool cap.

    ``avoid`` holds every name the problem carries (:func:`symbol_names` of ALL the
    formulas the search starts from): a generated constant never has one of them.
    """

    def __init__(self, max_steps: int, max_terms: int, timeout: Optional[int] = None,
                 avoid=frozenset()):
        self.budget = [max_steps]
        self.max_terms = max_terms
        self._fresh = [0]
        self._avoid = frozenset(avoid)
        # Set by tableau_model alone: the search is then for an open branch that IS a model
        # (see _close), and ``open_branch`` is the one it found.
        self.wants_model = False
        self.open_branch: Optional[frozenset] = None
        # ``timeout`` is in milliseconds, counted from the moment the search starts.
        self.deadline = None if timeout is None else time.perf_counter() + timeout / 1000.0

    def spend(self) -> bool:
        """Charge one step; False once the step budget is gone or the deadline has passed.

        The deadline is read at every step, so the search ends within one step's work
        of it. After it has passed the budget is emptied, which makes every pending
        branch return at once.
        """
        if self.budget[0] <= 0:
            return False
        if self.deadline is not None and time.perf_counter() > self.deadline:
            self.budget[0] = 0
            return False
        self.budget[0] -= 1
        return True

    def fresh_const(self) -> Constant:
        """The next generated constant: ``_t0``, ``_t1``, … skipping every name of the problem.

        A user constant spelled ``_t0`` is not the witness of an existential: the witness
        of ``∃x P(x)`` is an element nothing else is known about, so it must not be
        a symbol that another formula already talks about.
        """
        while True:
            name = f"_t{self._fresh[0]}"
            self._fresh[0] += 1
            if name not in self._avoid:
                return Constant(name)


def _rule(f: Node):
    """Classify ``f`` and return its expansion.

    Returns one of:
      ``("alpha", [comp, …])`` — add all components to the branch;
      ``("beta", [[…], […]])`` — split the branch (each list a new branch's adds);
      ``("delta", var, body, neg)`` — witness with a fresh constant;
      ``("gamma", var, body, neg)`` — universal, instantiate at terms.
    """
    if isinstance(f, And):
        return ("alpha", [f.left, f.right])
    if isinstance(f, Contrast):
        # Concession is truth-functionally conjunction (Contrast's own contract).
        return ("alpha", [f.left, f.right])
    if isinstance(f, Or):
        return ("beta", [[f.left], [f.right]])
    if isinstance(f, Implies):
        return ("beta", [[Not(f.left)], [f.right]])
    if isinstance(f, Iff):
        return ("beta", [[f.left, f.right], [Not(f.left), Not(f.right)]])
    if isinstance(f, Xor):
        return ("beta", [[f.left, Not(f.right)], [Not(f.left), f.right]])
    if isinstance(f, Count):
        # The distinct-witnesses expansion is plain FOL, which this tableau's
        # quantifier rules handle — the same lowering to_z3/to_prover9 use.
        return ("alpha", [f._expand()])
    if isinstance(f, Quantifier) and _q_kind(f) is not None:
        return ("delta" if _q_kind(f) == "∃" else "gamma", f.variable, f.formula, False)
    if isinstance(f, Not):
        g = f.formula
        if isinstance(g, Not):
            return ("alpha", [g.formula])
        if isinstance(g, And):
            return ("beta", [[Not(g.left)], [Not(g.right)]])
        if isinstance(g, Contrast):
            return ("beta", [[Not(g.left)], [Not(g.right)]])
        if isinstance(g, Or):
            return ("alpha", [Not(g.left), Not(g.right)])
        if isinstance(g, Implies):
            return ("alpha", [g.left, Not(g.right)])
        if isinstance(g, Iff):
            return ("beta", [[g.left, Not(g.right)], [Not(g.left), g.right]])
        if isinstance(g, Xor):
            return ("beta", [[g.left, g.right], [Not(g.left), Not(g.right)]])
        if isinstance(g, Count):
            return ("alpha", [Not(g._expand())])
        if isinstance(g, Quantifier) and _q_kind(g) is not None:
            return ("delta" if _q_kind(g) == "∀" else "gamma", g.variable, g.formula, True)
    if isinstance(f, (Cardinality,)) or (
            isinstance(f, Not) and isinstance(f.formula, Cardinality)):
        raise NotImplementedError(
            "tableau: a bare Cardinality term is not a formula, and cardinality "
            "comparisons are not first-order — evaluate them with "
            "semantics.tarski.satisfies / the finite model finder, or export to "
            "HOL via hol.secondorder.")
    raise ValueError(f"tableau: no rule for {type(f).__name__} {f.to_unicode_str()}")


def _instance(var: Variable, body: Node, neg: bool, term: Node) -> Node:
    """Return ``body[var:=term]``, negated when the source was ¬∃ / ∀ on the right."""
    inst = _subst_var(body, var, term)
    return Not(inst) if neg else inst


def _close(work: Tuple[Node, ...], lits: frozenset,
           gammas: Tuple[Tuple, ...], terms: Tuple[Node, ...],
           used: frozenset, ctx: "_Ctx") -> bool:
    """Return True iff this branch (and all its splits) close.

    The search is depth-first and runs in a loop: one pass of it is one rule application
    (or one closure test) and costs one step of ``ctx``. A branching rule puts its second
    alternative on a stack of pending branches and goes on with the first; a branch that
    closes takes the next pending one; the first branch that cannot close (saturated, the
    term pool full, or the steps or the deadline used up) ends the whole search with False.
    Nothing recurses, so how deep a branch may grow is bounded by the step budget alone,
    never by the interpreter's recursion limit.

    When ``ctx.wants_model`` is set, a branch that cannot close ends the search only if it is
    a model (:func:`_is_model`), and is then left in ``ctx.open_branch``. A branch that is
    none (its literals contradict a real identity, or a bound kept a formula from being
    used) is given up and the next pending one is searched, so a True then says "no model
    was found", not "every branch closed".
    """
    pending: List[Tuple] = []           # the alternatives still to close, the newest last
    while True:
        if not ctx.spend():
            return False

        closed = False
        if work:
            f, rest = work[0], work[1:]

            if _is_literal(f):
                if _closes_alone(f) or _complement_on(f, lits) is not None:
                    closed = True
                else:
                    if not (_holds_always(f) or f in lits):
                        # A new literal may introduce closed terms a universal can instantiate at.
                        lits = lits | {f}
                        terms = _terms_of(f, terms, ctx.max_terms)
                    work = rest
                    continue
            else:
                rule = _rule(f)
                kind = rule[0]
                if kind == "alpha":
                    work = tuple(rule[1]) + rest
                    continue
                if kind == "beta":
                    left, right = rule[1]
                    pending.append((tuple(right) + rest, lits, gammas, terms, used))
                    work = tuple(left) + rest
                    continue
                if kind == "delta":
                    _, var, body, neg = rule
                    if len(terms) < ctx.max_terms:
                        c = ctx.fresh_const()
                        work = (_instance(var, body, neg, c),) + rest
                        terms = terms + (c,)
                        continue
                    # Term-pool cap reached: give up on this branch (sound but incomplete).
                    if not ctx.wants_model:
                        return False
                    closed = True
                if kind == "gamma":
                    _, var, body, neg = rule
                    key = f
                    gammas = gammas + ((key, var, body, neg),)
                    pool = terms if terms else (ctx.fresh_const(),)
                    insts = tuple(_instance(var, body, neg, t) for t in pool)
                    used = used | {(key, t) for t in pool}
                    terms = terms if terms else pool
                    work = insts + rest
                    continue
                if not closed:
                    raise AssertionError(kind)
        else:
            # No compound work left: re-instantiate a universal at a term it has not used.
            instantiated = False
            for key, var, body, neg in gammas:
                for t in terms:
                    if (key, t) not in used:
                        work = (_instance(var, body, neg, t),)
                        used = used | {(key, t)}
                        instantiated = True
                        break
                if instantiated:
                    break
            if instantiated:
                continue
            # Saturated and not closed: an OPEN branch.
            if not ctx.wants_model:
                return False
            if _is_model(lits, bool(gammas), terms):
                ctx.open_branch = lits
                return False
            closed = True

        # This branch closed: go on with the next alternative, if there is one.
        if closed:
            if not pending:
                return True
            work, lits, gammas, terms, used = pending.pop()


def _is_model(lits: frozenset, has_gammas: bool, pool: Tuple[Node, ...]) -> bool:
    """True iff the literals of a saturated open branch are true together in a structure
    that makes every formula of the branch true.

    The structure has the terms of the pool for its elements, where two terms are one
    element iff the equations of the branch make them equal (the congruence closure of its
    positive identities), and a predicate holds of exactly the tuples a positive literal
    names. Two things can keep it from being a model of the branch:

    * a negative literal is violated: ``¬(s = t)`` or ``s ≠ t`` for equal ``s`` and ``t``
      (``¬(a = a)`` among them), or ``¬P(s)`` next to ``P(t)`` for equal ``s`` and ``t``;
    * the branch holds a universal and a term of its literals is missing from the pool (the
      pool was full): the universal was then never asked about that element.
    """
    terms = set()
    for lit in lits:
        terms |= closed_terms(lit)
    if has_gammas and not terms <= set(pool):
        return False
    signed: List[Tuple[Atom, bool]] = []
    for lit in lits:
        a, positive = (lit.formula, False) if isinstance(lit, Not) else (lit, True)
        assert isinstance(a, Atom)          # _is_literal lets nothing else onto a branch
        if _is_identity(a) and a.predicate == "≠":
            a, positive = Atom("=", a.args), not positive
        signed.append((a, positive))
    find = _congruence_closure(
        terms, [a.args for a, positive in signed if positive and _is_identity(a)])

    def image(atom: Atom) -> Tuple:
        return (atom.predicate, tuple(find(t) for t in atom.args))

    true_atoms = {image(a) for a, positive in signed if positive}
    for atom, positive in signed:
        if positive:
            continue
        if image(atom) in true_atoms:
            return False
        if _is_identity(atom) and find(atom.args[0]) == find(atom.args[1]):
            return False
    return True


def _congruence_closure(terms, equations):
    """The representative function of the least congruence on ``terms`` (a set closed under
    subterms) that contains ``equations`` (pairs of them): equal arguments give equal
    values of a function."""
    parent = {t: t for t in terms}

    def find(t: Node) -> Node:
        while parent.get(t, t) != t:
            t = parent[t]
        return t

    pending = list(equations)
    while pending:
        for s, t in pending:
            parent[find(s)] = find(t)
        pending = []
        by_shape: Dict[Tuple, Node] = {}
        for t in terms:
            arguments = tuple(find(a) for a in t._child_nodes())
            if not arguments:
                continue
            shape = (type(t), getattr(t, "name", None), arguments)
            other = by_shape.setdefault(shape, t)
            if find(other) != find(t):
                pending.append((other, t))
    return find


def _initial_terms(formulas, cap: int) -> Tuple[Node, ...]:
    """The γ-instantiation seed: the closed terms of the input, its free variables included.

    A FREE variable of the input is a PARAMETER of the problem: one unknown element, the
    same in every formula (the assignment-wise consequence relation, ``Γ ⊨ φ`` iff every
    structure AND assignment that satisfies ``Γ`` satisfies ``φ``), so it is treated as a
    constant (``valid ∀a.φ  ⟺  unsat ¬φ[a := fresh constant]``). That is how the
    resolution prover, the finite model finder, Z3 and cvc5 read it too: ``P(x) ⊢ P(alpha)``
    is not valid, ``P(x) ⊢ ∃y P(y)`` is. Without this a
    γ-formula was never instantiated at a free variable and e.g.
    ``¬∃x P(x) → ¬P(a)`` (free ``a``) was silently left unproved. A term over a parameter
    (``f(x)`` in ``P(f(x)) ⊢ ∃y P(y)``) is closed in the same sense.

    The pool may be capped, so its order matters: first the terms without a parameter,
    formula by formula, then the parameters, then the terms over them.
    """
    per_formula = [sorted(closed_terms(f), key=key_text) for f in formulas]
    terms: Tuple[Node, ...] = ()
    for rank in (0, 1, 2):
        ranked = [t for found in per_formula for t in found if _term_rank(t) == rank]
        if rank == 1:
            ranked.sort(key=lambda v: v.name)
        terms = _extend_pool(terms, ranked, cap)
    return terms


_SORTED_NODES = (SortedQuantifier, SortedConstant, SortedCount, SortedCardinality)


def _lower_sorted(formulas) -> List[Node]:
    """The formulas a tableau works on: ``formulas`` themselves, or their guard images.

    A many-sorted formula has no tableau rule of its own. It is read as the one-universe
    reading of the kit says (:func:`~unicode_logic_kit.fol.nodes.to_fol`): ``∀x:S φ`` is
    ``∀x (S(x) → φ)``, ``∃x:S φ`` is ``∃x (S(x) ∧ φ)`` and ``c:S`` is the constant ``c``.
    That image forgets two facts the reading needs: no sort is empty and a sorted
    constant lies in its sort. They are :func:`~unicode_logic_kit.fol.nodes.sort_axioms` of
    ALL the formulas, appended to the image as further members of the set the tableau
    refutes. The set is unsatisfiable under the definition exactly when the tableau of
    these roots closes; the axioms are never part of a negated conclusion, because the
    conclusion's negation is one member of the set and they are others.

    Formulas without a sorted node are returned as they are, so an unsorted problem is
    searched exactly as it always was.
    """
    formulas = list(formulas)
    if not any(isinstance(node, _SORTED_NODES) for f in formulas for node in f.walk()):
        return formulas
    return [to_fol(f) for f in formulas] + list(sort_axioms(*formulas))


def nesting_depth(*formulas: Node) -> int:
    """The deepest nesting of the nodes of ``formulas``: the most nodes on one path from a root down.

    A proposition ``A`` is 1, ``¬A`` is 2, and ``P(x)`` is 2 (the atom and its argument).
    Computed with a stack of its own, so it answers for a formula of any depth. A
    formula nested deeper than the interpreter's recursion limit lets the tableau's
    recursive helpers (the substitution of a term for a bound variable, the
    collection of ground terms, the hashing of a formula) raise
    :class:`RecursionError`; the search then ends as "no closed tableau" and this is
    the number that names the reason.
    """
    deepest = 0
    pending = [(formula, 1) for formula in formulas]
    while pending:
        node, depth = pending.pop()
        if depth > deepest:
            deepest = depth
        pending.extend((child, depth + 1) for child in node._child_nodes())
    return deepest


def tableau_closed(formulas, max_steps: int = 20000, max_terms: int = 8,
                   timeout: Optional[int] = None) -> bool:
    """Return True iff ``formulas`` are jointly unsatisfiable (every branch closes).

    Sound; complete and decidable for the propositional fragment. First-order
    ``γ``-instantiation is bounded by ``max_terms`` (the size of the per-branch term
    pool) and ``max_steps``, so a False on a first-order input is "no closed tableau
    within the bounds", never a claim of satisfiability. ``max_steps`` also bounds how
    long a branch can grow (every rule application on it is a step); the interpreter's
    recursion limit does not, because the search does not recurse over a branch. A
    formula nested deeper than the helpers that walk it can follow within that limit
    (see :func:`nesting_depth`) is a bound too: the call returns False, it never raises
    :class:`RecursionError`. ``timeout``
    (milliseconds, default none) is one more bound, checked at every step: the search
    returns False within one step's work of it.

    Many-sorted formulas are read with the guard reading of
    :func:`~unicode_logic_kit.fol.nodes.to_fol` and gain the background facts that reading
    needs, as further members of the set: every sort is non-empty and a sorted constant
    ``c:S`` lies in ``S`` (:func:`~unicode_logic_kit.fol.nodes.sort_axioms`). So
    ``∀x:Human Mortal(x), ¬Mortal(socrates:Human)`` is unsatisfiable and
    ``∀x:Human Mortal(x), ¬Mortal(socrates)`` is not.

    Modal/temporal/epistemic/deontic formulas have no classical rule; they are routed
    to the labelled modal tableau (over the system **K** by default — for other frames
    call :mod:`unicode_logic_kit.atp.modal_tableau` directly).
    """
    formulas = list(formulas)
    try:
        _reject_exotic(formulas, "tableau_closed")
        if _any_modal(formulas):
            from .modal_tableau import modal_tableau_closed
            return modal_tableau_closed(formulas, timeout=timeout)
        formulas = _lower_sorted(formulas)
        ctx = _Ctx(max_steps, max_terms, timeout, symbol_names(*formulas))
        return _close(tuple(formulas), frozenset(), (),
                      _initial_terms(formulas, max_terms), frozenset(), ctx)
    except RecursionError:
        return False


def is_valid_tableau(formula: Node, max_steps: int = 20000, max_terms: int = 8,
                     timeout: Optional[int] = None) -> bool:
    """Return True iff ``formula`` is valid — its negation's tableau closes.

    A modal formula is decided over the system **K** by the labelled modal tableau;
    use :func:`unicode_logic_kit.atp.modal_tableau.is_modal_valid` for other frames.
    ``timeout`` is as for :func:`tableau_closed`.
    """
    try:
        _reject_exotic([formula], "is_valid_tableau")
        if _any_modal([formula]):
            from .modal_tableau import is_modal_valid
            return is_modal_valid(formula, timeout=timeout)
    except RecursionError:
        return False
    return tableau_closed([Not(formula)], max_steps, max_terms, timeout)


def prove_tableau(premises, conclusion: Node, max_steps: int = 20000, max_terms: int = 8,
                  timeout: Optional[int] = None) -> bool:
    """Return True iff ``premises`` entail ``conclusion`` (premises + ¬conclusion close).

    For modal inputs this is **local** consequence over the system **K** (see
    :func:`unicode_logic_kit.atp.modal_tableau.modal_prove` for other frames).
    Many-sorted input is read as in :func:`tableau_closed`; ``timeout`` too.
    """
    return tableau_closed(list(premises) + [Not(conclusion)], max_steps, max_terms, timeout)


def tableau_model(formulas, max_steps: int = 20000, max_terms: int = 8,
                  timeout: Optional[int] = None) -> Optional[dict]:
    """Return a satisfying literal assignment of ``formulas``, or None if none was found.

    The literals of an open branch are returned as a dict mapping each atom's surface form
    to its truth value, and only a branch that is a model is returned: a saturated one, whose
    universals were instantiated at every term of its literals and whose literals hold
    together with ``=`` read as identity (``alpha = beta, P(alpha), ¬P(beta)`` has none).

    ``None`` is NOT the claim that ``formulas`` are unsatisfiable. It covers two cases: no
    branch is a model, or a bound (``max_steps``, ``max_terms``, ``timeout``) ended the
    search before one was found. ``tableau_closed(formulas)`` tells them apart where it can:
    True there means unsatisfiable. After a False raise the bounds, or ask
    :func:`~unicode_logic_kit.atp.z3_models.is_satisfiable`.

    A cardinality term ``|{v : φ}|`` is counted in a structure and a branch says nothing
    about its value, so a formula with one is refused by name (``NotImplementedError``).
    Two different atoms that print alike (the numeral
    ``1`` and a constant named ``1``, a free variable ``x`` and a constant named ``x``)
    would be ONE key of that dict, so an open branch that holds both is refused by name
    (``NotImplementedError``) instead of being reported with one of them lost.

    A modal model is a Kripke structure, not a flat literal assignment, so a modal
    input is rejected here with a pointer to
    :func:`unicode_logic_kit.atp.modal_tableau.modal_countermodel`, which returns a
    verified :class:`~unicode_logic_kit.semantics.kripke.KripkeModel`.

    For many-sorted input the assignment is over the guard image (see
    :func:`tableau_closed`): the sort predicates ``S(x)`` are atoms of it like any other.
    ``timeout`` is as for :func:`tableau_closed`; a formula nested too deep to walk (see
    there) gives ``None`` as well.
    """
    formulas = list(formulas)
    try:
        _reject_exotic(formulas, "tableau_model")
        for f in formulas:
            for sub in f.walk():
                if isinstance(sub, Cardinality):
                    raise NotImplementedError(
                        f"tableau_model: the cardinality {sub.to_unicode_str()} is a number "
                        "that is counted in a structure, and an open branch does not count "
                        "it. Evaluate the formula with semantics.tarski.satisfies or search "
                        "a structure with the finite model finder.")
        if _any_modal(formulas):
            raise NotImplementedError(
                "tableau_model: a modal formula's model is a Kripke structure, not a flat "
                "assignment — use unicode_logic_kit.atp.modal_tableau.modal_countermodel "
                "(or modal_decide) instead.")
        formulas = _lower_sorted(formulas)
        ctx = _Ctx(max_steps, max_terms, timeout, symbol_names(*formulas))
        ctx.wants_model = True
        _close(tuple(formulas), frozenset(), (),
               _initial_terms(formulas, max_terms), frozenset(), ctx)
        if ctx.open_branch is None:
            return None
        assignment = {}
        keys = AtomKeys("tableau_model")
        for lit in ctx.open_branch:
            if isinstance(lit, Not) and isinstance(lit.formula, Atom):
                assignment[keys.key(lit.formula)] = False
            elif isinstance(lit, Atom):
                assignment[keys.key(lit)] = True
        return assignment
    except RecursionError:
        return None


# ---------------------------------------------------------------------------
# Tier 3: a tableau PROOF OBJECT, recorded alongside the search above with
# zero effect on it (see _close_recording's docstring — it is a separate,
# additive function; every entry point above still calls the untouched
# original _close, so their behaviour is unchanged by everything below).
# Independently checked by :mod:`unicode_logic_kit.atp.tableau_check`, which
# never imports this module's rule-application machinery (``_rule``,
# ``_close``, ``_close_recording``, ``_instance``) — only the plain data
# classes below.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TableauStep:
    """One rule application in a recorded tableau proof — one node of its tree.

    Every step has exactly one ``parent_id`` (``0`` denotes the tableau's root —
    :attr:`TableauProof.root_formulas`, i.e. premises + ¬conclusion) and adds the
    formula(s) in ``produced`` to the branch it extends:

    - ``"alpha"`` (non-branching): ``produced`` is all of the principal formula's
      own components (e.g. both conjuncts of an ``And``) — one child step.
    - ``"beta"`` (branching): recorded as TWO SIBLING steps sharing the same
      ``parent_id`` *and* the same ``principal_formula`` — one per branch, each
      with ``branch_split=True`` and its own alternative in ``produced``.
    - ``"gamma"`` (∀-instantiation): ``produced`` and ``terms`` are parallel
      tuples of the same length — ``produced[i]`` is the principal formula's
      matrix with its bound variable substituted by ``terms[i]``. A single step
      may instantiate at several terms at once (the initial encounter of a
      universal instantiates at every ground term already on the branch); a
      later re-instantiation on saturation is always a single-term step.
    - ``"delta"`` (∃-witness): ``produced`` is a single formula — the principal
      formula's matrix substituted by the fresh witnessing constant recorded in
      ``fresh_constant``.

    ``step_id`` is 1-based and equal to the step's position in
    :attr:`TableauProof.steps` (mirrors :class:`atp.resolution_check
    .ResolutionStep`'s ``index`` convention).
    """

    step_id: int
    parent_id: int
    rule: str
    principal_formula: Node
    produced: Tuple[Node, ...]
    branch_split: bool = False
    terms: Tuple[Node, ...] = ()
    fresh_constant: Optional[Node] = None

    def __post_init__(self):
        """Coerce ``produced``/``terms`` to tuples for hashability."""
        object.__setattr__(self, "produced", tuple(self.produced))
        object.__setattr__(self, "terms", tuple(self.terms))

    def to_dict(self) -> dict:
        return {
            "step_id": self.step_id,
            "parent_id": self.parent_id,
            "rule": self.rule,
            "principal_formula": self.principal_formula.to_dict(),
            "produced": [f.to_dict() for f in self.produced],
            "branch_split": self.branch_split,
            "terms": [t.to_dict() for t in self.terms],
            "fresh_constant": self.fresh_constant.to_dict() if self.fresh_constant is not None else None,
        }


@dataclass(frozen=True)
class TableauClosure:
    """One closed branch's closure pair, with the node IDs where both lie.

    ``leaf_id`` is the tree node (``0``, or a :class:`TableauStep`'s ``step_id``)
    at which the branch closes — it must be a genuine leaf (no step cites it as a
    parent). ``literal`` is the formula whose processing triggered the closure;
    ``literal_step_id`` names the branch node where it actually occurs (``0`` for
    a root formula, else a step whose ``produced`` contains it). When ``literal``
    is ⊥ itself the branch is self-closing and ``complement``/``complement_step_id``
    are both ``None``; otherwise ``complement`` is ``literal``'s complementary
    formula (``¬φ`` for ``φ``, where ``a ≠ b`` is another spelling of ``¬(a = b)``) and
    ``complement_step_id`` names where IT occurs on the same branch.
    """

    leaf_id: int
    literal: Node
    literal_step_id: int
    complement: Optional[Node] = None
    complement_step_id: Optional[int] = None

    def to_dict(self) -> dict:
        return {
            "leaf_id": self.leaf_id,
            "literal": self.literal.to_dict(),
            "literal_step_id": self.literal_step_id,
            "complement": self.complement.to_dict() if self.complement is not None else None,
            "complement_step_id": self.complement_step_id,
        }


@dataclass(frozen=True)
class TableauProof:
    """A full recorded tableau proof: the root formulas, the rule-application
    tree, and every closed branch's closure pair.

    This records what the search DID — it is not itself a certificate that the
    search was sound. Call :func:`unicode_logic_kit.atp.tableau_check
    .check_tableau_proof` to verify one independently before trusting it.
    """

    root_formulas: Tuple[Node, ...]
    steps: Tuple[TableauStep, ...] = ()
    closures: Tuple[TableauClosure, ...] = ()

    def __post_init__(self):
        """Coerce ``root_formulas``/``steps``/``closures`` to tuples for hashability."""
        object.__setattr__(self, "root_formulas", tuple(self.root_formulas))
        object.__setattr__(self, "steps", tuple(self.steps))
        object.__setattr__(self, "closures", tuple(self.closures))

    def to_dict(self) -> dict:
        return {
            "root_formulas": [f.to_dict() for f in self.root_formulas],
            "steps": [s.to_dict() for s in self.steps],
            "closures": [c.to_dict() for c in self.closures],
        }


class _Recorder:
    """Builds a :class:`TableauProof` tree alongside :func:`_close_recording`.

    Pure bookkeeping: every method here only records what the search already
    decided (see :func:`_close_recording`'s docstring) — nothing here feeds back
    into a decision, so recording cannot change the search's order or result.
    """

    def __init__(self):
        self._next_id = 1
        self.steps: List[TableauStep] = []
        self.steps_by_id: Dict[int, TableauStep] = {}
        self.closures: List[TableauClosure] = []

    def add(self, parent_id: int, rule: str, principal: Node, produced,
            branch_split: bool = False, terms=(), fresh_constant: Optional[Node] = None) -> int:
        """Append a new :class:`TableauStep`, returning its fresh ``step_id``."""
        step_id = self._next_id
        self._next_id += 1
        step = TableauStep(step_id, parent_id, rule, principal, tuple(produced),
                           branch_split, tuple(terms), fresh_constant)
        self.steps.append(step)
        self.steps_by_id[step_id] = step
        return step_id

    def _origin(self, formula: Node, node_id: int, root_formulas) -> int:
        """The nearest branch node (searching leaf-to-root) whose ``produced``
        (or, at ``0``, ``root_formulas``) contains ``formula``."""
        cur = node_id
        while cur != 0:
            step = self.steps_by_id[cur]
            if any(formula == p for p in step.produced):
                return cur
            cur = step.parent_id
        return 0

    def close(self, node_id: int, root_formulas, literal: Node,
              complement: Optional[Node] = None) -> None:
        """Record a branch closure at ``node_id`` (see :class:`TableauClosure`)."""
        literal_id = self._origin(literal, node_id, root_formulas)
        complement_id = self._origin(complement, node_id, root_formulas) if complement is not None else None
        self.closures.append(TableauClosure(node_id, literal, literal_id, complement, complement_id))


def _close_recording(work: Tuple[Node, ...], lits: frozenset,
                     gammas: Tuple[Tuple, ...], terms: Tuple[Node, ...],
                     used: frozenset, ctx: "_Ctx", rec: "_Recorder",
                     node_id: int, root_formulas: Tuple[Node, ...]) -> bool:
    """A recording twin of :func:`_close` — the engine behind :func:`prove_tableau_detailed`.

    Line-for-line the same search as :func:`_close` — same term pools, the same
    ``ctx.fresh_const()`` call sequence, the same budget accounting, the same
    (deterministic, backtracking-free) control flow — with a :class:`_Recorder`
    call added at every point :func:`_close` makes a decision, so the two never
    diverge in VERDICT for the same inputs. Kept as a wholly separate function
    (rather than adding recorder hooks to ``_close`` itself) specifically so
    :func:`prove_tableau` and every other existing entry point above keep
    calling the untouched original: this function has zero effect on their
    behaviour, by construction, not merely by argument.

    Because the search is deterministic and never backtracks (every choice —
    which fresh constant, which pool terms, which unused ``(key, t)`` pair to
    reinstantiate — is made once, immediately, never retried), a top-level
    ``True`` return means every :class:`TableauStep`/:class:`TableauClosure`
    recorded during the whole call genuinely lies on the closed proof: nothing
    here is spliced out afterwards, and nothing is recorded that a failed
    sub-call later discards (a ``False`` anywhere ends the whole search, which is why
    :func:`prove_tableau_detailed` simply discards the whole recorder when the top call
    returns ``False``).

    Like :func:`_close` it runs in a loop with a stack of pending branches instead of
    recursing; a branching rule records both of its steps before the first alternative is
    searched, as the recursive search did, so the step numbers of the proof are the same.
    """
    pending: List[Tuple] = []           # the alternatives still to close, the newest last
    while True:
        if not ctx.spend():
            return False

        closed = False
        if work:
            f, rest = work[0], work[1:]

            if _is_literal(f):
                complement = _complement_on(f, lits)
                if _closes_alone(f):
                    rec.close(node_id, root_formulas, f)
                    closed = True
                elif complement is not None:
                    rec.close(node_id, root_formulas, f, complement)
                    closed = True
                else:
                    if not (_holds_always(f) or f in lits):
                        lits = lits | {f}
                        terms = _terms_of(f, terms, ctx.max_terms)
                    work = rest
                    continue
            else:
                rule = _rule(f)
                kind = rule[0]
                if kind == "alpha":
                    node_id = rec.add(node_id, "alpha", f, rule[1])
                    work = tuple(rule[1]) + rest
                    continue
                if kind == "beta":
                    left, right = rule[1]
                    left_id = rec.add(node_id, "beta", f, left, branch_split=True)
                    right_id = rec.add(node_id, "beta", f, right, branch_split=True)
                    pending.append((tuple(right) + rest, lits, gammas, terms, used, right_id))
                    work = tuple(left) + rest
                    node_id = left_id
                    continue
                if kind == "delta":
                    _, var, body, neg = rule
                    if len(terms) >= ctx.max_terms:
                        # Term-pool cap reached: give up on this branch (sound but incomplete) —
                        # mirrors _close exactly; this path is never on a path that ends up True.
                        return False
                    c = ctx.fresh_const()
                    inst = _instance(var, body, neg, c)
                    node_id = rec.add(node_id, "delta", f, (inst,), fresh_constant=c)
                    work = (inst,) + rest
                    terms = terms + (c,)
                    continue
                if kind == "gamma":
                    _, var, body, neg = rule
                    key = f
                    gammas = gammas + ((key, var, body, neg),)
                    pool = terms if terms else (ctx.fresh_const(),)
                    insts = tuple(_instance(var, body, neg, t) for t in pool)
                    used = used | {(key, t) for t in pool}
                    terms = terms if terms else pool
                    node_id = rec.add(node_id, "gamma", f, insts, terms=pool)
                    work = insts + rest
                    continue
                raise AssertionError(kind)
        else:
            # No compound work left: re-instantiate a universal at a term it has not used.
            instantiated = False
            for key, var, body, neg in gammas:
                for t in terms:
                    if (key, t) not in used:
                        inst = _instance(var, body, neg, t)
                        node_id = rec.add(node_id, "gamma", key, (inst,), terms=(t,))
                        work = (inst,)
                        used = used | {(key, t)}
                        instantiated = True
                        break
                if instantiated:
                    break
            if instantiated:
                continue
            # Saturated and not closed: an OPEN branch — never reached on a path that ends up True.
            return False

        # This branch closed: go on with the next alternative, if there is one.
        if closed:
            if not pending:
                return True
            work, lits, gammas, terms, used, node_id = pending.pop()


def _search_detailed(premises, conclusion: Node, max_steps: int = 20000,
                     max_terms: int = 8, timeout: Optional[int] = None):
    """:func:`prove_tableau_detailed`, returning ``(proof, nesting)``.

    ``nesting`` is ``None`` unless the search ended because a formula was nested deeper
    than its helpers can walk within the interpreter's recursion limit; it is then the
    :func:`nesting_depth` of the problem, and ``proof`` is ``None``.
    """
    formulas = list(premises) + [Not(conclusion)]
    try:
        _reject_exotic(formulas, "prove_tableau_detailed")
        if _any_modal(formulas):
            raise NotImplementedError(
                "prove_tableau_detailed: modal tableaux do not build a detailed proof "
                "object here — use modal_tableau.modal_prove for the plain verdict.")
        formulas = _lower_sorted(formulas)
        root_formulas = tuple(formulas)
        ctx = _Ctx(max_steps, max_terms, timeout, symbol_names(*formulas))
        rec = _Recorder()
        closed = _close_recording(
            root_formulas, frozenset(), (), _initial_terms(formulas, max_terms),
            frozenset(), ctx, rec, 0, root_formulas)
        if not closed:
            return None, None
        return TableauProof(root_formulas, tuple(rec.steps), tuple(rec.closures)), None
    except RecursionError:
        return None, nesting_depth(*formulas)


def prove_tableau_detailed(premises, conclusion: Node, max_steps: int = 20000,
                           max_terms: int = 8,
                           timeout: Optional[int] = None) -> Optional["TableauProof"]:
    """Return a :class:`TableauProof` if a closed tableau is found within budget, else ``None``.

    Builds the SAME tableau :func:`prove_tableau` would — :func:`_close_recording`
    mirrors :func:`_close` exactly (see its docstring) — plus a proof object
    recording every rule application and every branch's closure pair.

    ``None`` is NEVER a verdict of invalidity, exactly as for :func:`prove_tableau`:
    it only means no closed tableau was found within ``max_steps``/``max_terms``/
    ``timeout`` (first-order γ-instantiation is merely semi-decidable; ``timeout`` is in
    milliseconds, default none, and is checked at every step). The length of a branch is
    bounded by ``max_steps``, not by the interpreter's recursion limit; a formula nested
    deeper than the helpers that walk it can follow (see :func:`nesting_depth`) is a bound
    too and gives ``None``, never :class:`RecursionError`. Call
    :func:`unicode_logic_kit.atp.tableau_check.check_tableau_proof` to independently
    verify a returned proof before trusting it — this function's own bookkeeping is
    not a soundness guarantee.

    For many-sorted input the proof's root formulas are the guard images of the premises
    and of the negated conclusion followed by the background facts of
    :func:`~unicode_logic_kit.fol.nodes.sort_axioms` (see :func:`tableau_closed`); the
    checker derives the same roots from the premises and the conclusion.

    Raises the same ``NotImplementedError`` as :func:`prove_tableau` for a
    non-classical node family. A modal input is also rejected here (with a
    pointer to :mod:`unicode_logic_kit.atp.modal_tableau`) since the labelled modal
    tableau does not build a detailed proof object of this shape.
    """
    return _search_detailed(premises, conclusion, max_steps, max_terms, timeout)[0]
