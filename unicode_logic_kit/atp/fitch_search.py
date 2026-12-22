"""Recursive backtracking proof *search* for Fitch natural deduction.

Where :mod:`unicode_logic_kit.atp.fitch` *checks* a hand-written proof, this module
*finds* one: a goal-directed, depth-bounded backtracking search that builds an
actual :class:`~unicode_logic_kit.atp.fitch.Proof` for the classical propositional
and first-order fragment.

**Soundness is free.** Whatever the search assembles is handed to ``check_proof``
before it is returned, so a bug in the search or the proof-assembly can only make
it *fail to find* a proof — never return an unsound one. ``find_fitch_proof``
returning ``None`` means "no proof found within the bounds"; for a first-order
problem that is all it can mean.

Two searches run one after the other. The **goal-directed** one looks for a short,
readable proof with introduction and elimination rules, within a depth bound:

1. **Forward saturation** — cheap eliminations (∧E, →E, ↔E, ¬¬E, ⊥I, and bounded
   ∀E instantiation) are applied to a fixpoint, so anything directly derivable is
   found before any branching.
2. **Goal-directed introduction** — for a goal with a main connective, the matching
   introduction rule (∧I, →I via an assumption box, ¬I, ∨I, ↔I, ∀I via an
   eigenvariable box, ∃I via a witness term).
3. **Elimination by case split** — ∨E over an available disjunction, ∃E over an
   available existential (with a fresh eigenvariable).
4. **Reductio (RAA)** — assume ¬goal and derive ⊥; it proves goals, such as
   ``P ∨ ¬P``, that no introduction rule reaches.

The **systematic** one (:class:`_Systematic`) is what makes the search complete for the
propositional fragment. It has a rule for every connective in both roles, as the goal
and as a hypothesis, and each rule is invertible: its subgoals hold whenever the sequent
does. So it never has to try an alternative, a hypothesis is used up when its rule has
run, and a branch that ends with nothing left to use is a countermodel. Quantifiers are
instantiated in rounds at a growing pool of terms. It runs first: it decides a
propositional problem, and once it has a proof the goal-directed search only looks for a
shorter one.

Public API: :func:`find_fitch_proof`, :func:`fitch_prove`, :func:`is_valid_fitch`.
"""

from typing import Dict, FrozenSet, List, Optional, Tuple

from ..fol.nodes import (
    Node, Atom, Not, And, Or, Xor, Implies, Iff, Quantifier, Variable, Constant,
)
from ..fol._msfl_nodes import key_text
from ..fol._truth_constants import is_true_constant
from .fitch import (
    Proof, Subproof, Line, premise, assume, line, flag, closed_terms,
    FALSUM, is_falsum, verify_proof, _canon_q, _subst_var, _free_vars, _q_kind, _term_rank,
)
from .._deadline import time_limited


# A search result is an abstract derivation term — a tagged tuple describing HOW a
# formula is obtained, with no line numbers yet (the assembler adds those):
#   ("ref",  f)                              — cite an in-scope line holding f
#   ("rule", tag, f, [deriv...], extra)      — a flat rule (∧I/∧E/∨I/→E/↔E/¬E/⊥I/⊥E/∀E/∃I)
#   ("impI", A, B, body)                     — →I: box [assume A ⊢ B]
#   ("notI", A, body)                        — ¬I: box [assume A ⊢ ⊥]
#   ("raa",  goal, body)                     — RAA: box [assume ¬goal ⊢ ⊥]
#   ("iffI", A, B, body1, body2)             — ↔I: boxes [A⊢B], [B⊢A]
#   ("orE",  disj_deriv, A, B, body1, body2, goal)  — ∨E
#   ("allI", x, phi, e, body)                — ∀I: flag box [e ⊢ phi[x:=e]]
#   ("exE",  ex_deriv, e, phi_e, body, goal) — ∃E: box [assume phi_e flag e ⊢ goal]
#   ("let",  f, deriv, body)                 — derive f first; body cites it as ("ref", f)

Deriv = tuple


# ---------------------------------------------------------------------------
# Terms and fresh variables
# ---------------------------------------------------------------------------


def _all_names(node: Node, acc: set) -> None:
    """Collect every variable name (free or bound) occurring in ``node``."""
    if isinstance(node, Variable):
        acc.add(node.name)
    if isinstance(node, Quantifier):
        acc.add(node.variable.name)
    for child in node._child_nodes():
        _all_names(child, acc)


def _in_order(terms) -> List[Node]:
    """``terms`` in the order a search tries them: shallow terms first (a pool that is cut
    then never starves a small term for ever deeper ones), those without a parameter before
    the others, and last by the bare names of the constants, so that the quotes of a quoted
    constant play no part in it."""
    return sorted(terms, key=lambda t: (t.depth(), _term_rank(t), key_text(t)))


#: Steps of one goal-directed attempt (one depth), and of one systematic search.
_ATTEMPT_STEPS = 60000
#: Steps of a goal-directed attempt when a proof is already in hand and only a shorter one
#: is looked for.
_POLISH_STEPS = 2000


class _Search:
    """Holds the immutable problem context (term pool, fresh-name source, budget)."""

    def __init__(self, premises: List[Node], goal: Node, max_depth: int,
                 steps: int = _ATTEMPT_STEPS):
        self.max_depth = max_depth
        self.budget = [steps]                 # per-attempt step backstop
        names: set = set()
        terms: set = set()
        for f in list(premises) + [goal]:
            _all_names(f, names)
            terms |= closed_terms(f)
        if not terms:
            terms.add(Constant("a"))          # a witness/instantiation term must exist
        self.used_names = names
        self.base_terms = _in_order(terms)
        self._eigen = [0]

    def fresh_var(self) -> Variable:
        """Return a globally fresh eigenvariable not occurring anywhere in the problem."""
        while True:
            name = f"_e{self._eigen[0]}"
            self._eigen[0] += 1
            if name not in self.used_names:
                self.used_names.add(name)
                return Variable(name)


# ---------------------------------------------------------------------------
# Forward saturation
# ---------------------------------------------------------------------------

def _saturate(derivs: Dict[Node, Deriv], terms: List[Node]) -> None:
    """Close ``derivs`` under cheap eliminations (mutates it in place)."""
    pool = terms
    changed = True
    rounds = 0
    while changed and rounds < 40:
        changed = False
        rounds += 1
        for f in list(derivs):
            if isinstance(f, And):
                for part in (f.left, f.right):
                    if part not in derivs:
                        derivs[part] = ("rule", "∧E", part, [derivs[f]], ())
                        changed = True
            elif isinstance(f, Not) and isinstance(f.formula, Not):
                inner = f.formula.formula
                if inner not in derivs:
                    derivs[inner] = ("rule", "¬E", inner, [derivs[f]], ())
                    changed = True
            elif isinstance(f, Iff):
                if f.left in derivs and f.right not in derivs:
                    derivs[f.right] = ("rule", "↔E", f.right, [derivs[f], derivs[f.left]], ())
                    changed = True
                if f.right in derivs and f.left not in derivs:
                    derivs[f.left] = ("rule", "↔E", f.left, [derivs[f], derivs[f.right]], ())
                    changed = True
            elif isinstance(f, Implies):
                if f.left in derivs and f.right not in derivs:
                    derivs[f.right] = ("rule", "→E", f.right, [derivs[f], derivs[f.left]], ())
                    changed = True
            elif isinstance(f, Quantifier) and _q_kind(f) == "∀":
                for t in pool:
                    inst = _subst_var(f.formula, f.variable, t)
                    if inst not in derivs:
                        derivs[inst] = ("rule", "∀E", inst, [derivs[f]], (t,))
                        changed = True
        if FALSUM not in derivs:
            for f in list(derivs):
                if Not(f) in derivs:
                    derivs[FALSUM] = ("rule", "⊥I", FALSUM, [derivs[f], derivs[Not(f)]], ())
                    changed = True
                    break
        if FALSUM not in derivs:
            # A fact that IS a falsum (the truth constant `$false`) puts a contradiction
            # in scope on its own: ⊥E turns it into the search's own ⊥.
            for f in list(derivs):
                if is_falsum(f):
                    derivs[FALSUM] = ("rule", "⊥E", FALSUM, [derivs[f]], ())
                    changed = True
                    break


def _extend(derivs: Dict[Node, Deriv], formula: Node) -> Dict[Node, Deriv]:
    """Return a copy of ``derivs`` with ``formula`` added as a base (Ref) fact."""
    new = dict(derivs)
    if formula not in new:
        new[formula] = ("ref", formula)
    return new


# ---------------------------------------------------------------------------
# The search
# ---------------------------------------------------------------------------

def _search(derivs: Dict[Node, Deriv], goal: Node, depth: int,
            ctx: "_Search", terms: List[Node]) -> Optional[Deriv]:
    """Find an abstract derivation of ``goal`` from ``derivs``, or None within bounds.

    ``terms`` is the instantiation/witness term set in scope on this branch — the
    problem's ground terms plus the eigenvariables of enclosing ∀I / ∃E boxes. It is
    threaded (not global) so the universal-instantiation pool stays bounded per path.
    """
    if ctx.budget[0] <= 0:
        return None
    ctx.budget[0] -= 1

    derivs = dict(derivs)
    _saturate(derivs, terms)
    if goal in derivs:
        return derivs[goal]
    if is_true_constant(goal):
        return ("rule", "⊤I", goal, [], ())     # the truth constant needs no premise
    # Ex falso quodlibet: once a contradiction is in scope, any goal follows (the
    # search's own ⊥ is the goal it is looking for; the truth constant `$false` is an
    # ordinary goal that ⊥E reaches like any other).
    if FALSUM in derivs and goal != FALSUM:
        return ("rule", "⊥E", goal, [derivs[FALSUM]], ())
    if depth <= 0:
        return None

    found = _try_intro(derivs, goal, depth, ctx, terms)
    if found is not None:
        return found

    # Elimination by case split on an available disjunction.
    for f in list(derivs):
        if isinstance(f, Or):
            d1 = _search(_extend(derivs, f.left), goal, depth - 1, ctx, terms)
            if d1 is None:
                continue
            d2 = _search(_extend(derivs, f.right), goal, depth - 1, ctx, terms)
            if d2 is None:
                continue
            return ("orE", derivs[f], f.left, f.right, d1, d2, goal)

    # ∃-elimination over an available existential (fresh eigenvariable).
    for f in list(derivs):
        if isinstance(f, Quantifier) and _q_kind(f) == "∃":
            e = ctx.fresh_var()
            phi_e = _subst_var(f.formula, f.variable, e)
            body = _search(_extend(derivs, phi_e), goal, depth - 1, ctx, terms + [e])
            if body is not None and e not in _free_vars(goal) and e not in _free_vars(f):
                return ("exE", derivs[f], e, phi_e, body, goal)

    # Backward chaining: prove ``goal`` via an available implication X → goal.
    for f in list(derivs):
        if isinstance(f, Implies) and f.right == goal and f.left != goal:
            d = _search(derivs, f.left, depth - 1, ctx, terms)
            if d is not None:
                return ("rule", "→E", goal, [derivs[f], d], ())

    # Reductio ad absurdum (classical completeness for the propositional fragment).
    if goal != FALSUM:
        body = _search(_extend(derivs, Not(goal)), FALSUM, depth - 1, ctx, terms)
        if body is not None:
            return ("raa", goal, body)

    return None


def _try_intro(derivs: Dict[Node, Deriv], goal: Node, depth: int,
               ctx: "_Search", terms: List[Node]) -> Optional[Deriv]:
    """Try the introduction rule for ``goal``'s main connective."""
    if isinstance(goal, And):
        d1 = _search(derivs, goal.left, depth - 1, ctx, terms)
        if d1 is None:
            return None
        d2 = _search(derivs, goal.right, depth - 1, ctx, terms)
        if d2 is None:
            return None
        return ("rule", "∧I", goal, [d1, d2], ())

    if isinstance(goal, Implies):
        body = _search(_extend(derivs, goal.left), goal.right, depth - 1, ctx, terms)
        if body is not None:
            return ("impI", goal.left, goal.right, body)
        return None

    if isinstance(goal, Not):
        body = _search(_extend(derivs, goal.formula), FALSUM, depth - 1, ctx, terms)
        if body is not None:
            return ("notI", goal.formula, body)
        return None

    if isinstance(goal, Iff):
        d1 = _search(_extend(derivs, goal.left), goal.right, depth - 1, ctx, terms)
        if d1 is None:
            return None
        d2 = _search(_extend(derivs, goal.right), goal.left, depth - 1, ctx, terms)
        if d2 is None:
            return None
        return ("iffI", goal.left, goal.right, d1, d2)

    if isinstance(goal, Or):
        d = _search(derivs, goal.left, depth - 1, ctx, terms)
        if d is not None:
            return ("rule", "∨I", goal, [d], ())
        d = _search(derivs, goal.right, depth - 1, ctx, terms)
        if d is not None:
            return ("rule", "∨I", goal, [d], ())
        return None

    if isinstance(goal, Quantifier) and _q_kind(goal) == "∀":
        e = ctx.fresh_var()
        phi_e = _subst_var(goal.formula, goal.variable, e)
        body = _search(derivs, phi_e, depth - 1, ctx, terms + [e])
        if body is not None:
            return ("allI", goal.variable, goal.formula, e, body)
        return None

    if isinstance(goal, Quantifier) and _q_kind(goal) == "∃":
        for t in terms:
            witness = _subst_var(goal.formula, goal.variable, t)
            d = _search(derivs, witness, depth - 1, ctx, terms)
            if d is not None:
                return ("rule", "∃I", goal, [d], (t,))
        return None

    if goal == FALSUM:
        # Prove ⊥ from a fact f by proving its negation, or from ¬g by proving g.
        for f in list(derivs):
            if isinstance(f, Not):
                proven = _search(derivs, f.formula, depth - 1, ctx, terms)
                if proven is not None:
                    return ("rule", "⊥I", FALSUM, [proven, derivs[f]], ())
            else:
                neg = _search(derivs, Not(f), depth - 1, ctx, terms)
                if neg is not None:
                    return ("rule", "⊥I", FALSUM, [derivs[f], neg], ())
        return None

    return None


# ---------------------------------------------------------------------------
# The systematic search: invertible rules only
# ---------------------------------------------------------------------------

class _NoProof(Exception):
    """The systematic search met a branch it cannot close.

    ``refuted`` is True when the branch is a countermodel (every rule has run and nothing
    contradicts), False when a bound ended the search before that was known."""

    def __init__(self, refuted: bool):
        super().__init__(refuted)
        self.refuted = refuted


#: A finished part of a proof: the derivation, and the formulas it cites from its context.
_Part = Tuple[Deriv, FrozenSet[Node]]


class _Systematic:
    """Derive a goal from hypotheses by rules whose subgoals hold whenever the sequent does.

    ``facts`` is the set of formulas that can be cited; ``todo`` are the facts whose rule
    has not run yet, in order. A goal with an introduction rule that is invertible (∧, →, ¬,
    ↔, ∀) is reduced by it. Any other goal is assumed false, and ⊥ is derived: every fact
    of ``todo`` is then taken apart by its own rule and dropped from ``todo``,

    ==========  =====================================================================
    ``A ∧ B``   ∧E twice
    ``¬¬A``     ¬E
    ``A ∨ B``   ∨E: ⊥ from ``A`` and ⊥ from ``B``
    ``A → B``   prove ``A`` and go on with ``B`` (if ``A`` is not provable, ``¬A`` refutes
                the sequent)
    ``A ↔ B``   prove ``A`` by refuting ``¬A`` (which gives ``¬B``); go on with both sides
    ``¬A``      prove ``A``, for a compound ``A``
    ``∃x A``    ∃E with a fresh eigenvariable
    ``∀x A``    instances at every term of the pool, in rounds; ``¬∃x A`` likewise
    ==========  =====================================================================

    A branch that has used everything and holds no contradictory pair makes its literals
    true together, so the sequent is not provable and the whole search ends
    (:class:`_NoProof`). Every step gets a fact into ``facts`` as a line of its own (the tag
    ``let``) and keeps the line only if something cites it.
    """

    #: How many terms one round of instantiation may use.
    MAX_TERMS = 12

    def __init__(self, ctx: "_Search", rounds: int):
        self.ctx = ctx
        self.rounds = rounds

    # -- building blocks ----------------------------------------------------

    @staticmethod
    def _cite(f: Node) -> _Part:
        return ("ref", f), frozenset((f,))

    @staticmethod
    def _step(rule: str, formula: Node, *parts: _Part, extra=()) -> _Part:
        """A flat rule applied to finished parts."""
        uses = frozenset().union(*(uses for _, uses in parts))
        return ("rule", rule, formula, [d for d, _ in parts], extra), uses

    @staticmethod
    def _boxed(part: _Part, assumption: Node) -> _Part:
        """``part`` as the body of a box that assumes ``assumption``."""
        return part[0], part[1] - {assumption}

    @staticmethod
    def _with(formula: Node, part: _Part, body: _Part) -> _Part:
        """``body`` after a line that derives ``formula`` by ``part`` (if it is cited)."""
        if formula not in body[1]:
            return body
        return (("let", formula, part[0], body[0]), part[1] | (body[1] - {formula}))

    def _refute(self, facts, todo, assumption: Node, gammas, terms) -> _Part:
        """⊥ from the facts and ``assumption``, as the body of a box."""
        return self._boxed(self.falsum(facts | {assumption}, todo + (assumption,), gammas, terms),
                           assumption)

    # -- the goal -----------------------------------------------------------

    def goal(self, facts: FrozenSet[Node], todo: Tuple[Node, ...], goal: Node,
             gammas: Tuple, terms: Tuple[Node, ...]) -> _Part:
        """A derivation of ``goal`` from ``facts``; raises :class:`_NoProof` if there is none."""
        if self.ctx.budget[0] <= 0:
            raise _NoProof(refuted=False)
        self.ctx.budget[0] -= 1
        if goal in facts:
            return self._cite(goal)
        if goal == FALSUM:
            return self.falsum(facts, todo, gammas, terms)
        if is_falsum(goal):
            return self._step("⊥E", goal, self.falsum(facts, todo, gammas, terms))
        if is_true_constant(goal):
            return ("rule", "⊤I", goal, [], ()), frozenset()
        if isinstance(goal, And):
            return self._step("∧I", goal, self.goal(facts, todo, goal.left, gammas, terms),
                              self.goal(facts, todo, goal.right, gammas, terms))
        if isinstance(goal, Implies):
            body, uses = self._boxed(
                self.goal(facts | {goal.left}, todo + (goal.left,), goal.right, gammas, terms),
                goal.left)
            return ("impI", goal.left, goal.right, body), uses
        if isinstance(goal, Not):
            body, uses = self._refute(facts, todo, goal.formula, gammas, terms)
            return ("notI", goal.formula, body), uses
        if isinstance(goal, Iff):
            a, b = goal.left, goal.right
            there, uses1 = self._boxed(self.goal(facts | {a}, todo + (a,), b, gammas, terms), a)
            back, uses2 = self._boxed(self.goal(facts | {b}, todo + (b,), a, gammas, terms), b)
            return ("iffI", a, b, there, back), uses1 | uses2
        if isinstance(goal, Quantifier) and _q_kind(goal) == "∀":
            e = self.ctx.fresh_var()
            body, uses = self.goal(facts, todo, _subst_var(goal.formula, goal.variable, e),
                                   gammas, terms + (e,))
            return ("allI", goal.variable, goal.formula, e, body), uses
        denied = Not(goal)
        if isinstance(goal, Or):
            if denied in facts:
                return self._disjunct(facts, todo, goal, gammas, terms)
            contradiction = self._step(
                "⊥I", FALSUM, self._disjunct(facts | {denied}, todo, goal, gammas, terms),
                self._cite(denied))
            body, uses = self._boxed(contradiction, denied)
        elif denied in facts:
            return self._step("⊥E", goal, self.falsum(facts, todo, gammas, terms))
        else:
            body, uses = self._refute(facts, todo, denied, gammas, terms)
        return ("raa", goal, body), uses

    def _disjunct(self, facts, todo, goal: Or, gammas, terms) -> _Part:
        """``A ∨ B`` from the facts, among which is ``¬(A ∨ B)``: that gives ``¬A``, so ``B``
        has to follow."""
        a, b = goal.left, goal.right
        not_a = Not(a)
        body, uses = self._boxed(
            self._step("⊥I", FALSUM, self._step("∨I", goal, self._cite(a)),
                       self._cite(Not(goal))), a)
        rest = self.goal(facts | {not_a}, todo + (not_a,), b, gammas, terms)
        return self._with(not_a, (("notI", a, body), uses), self._step("∨I", goal, rest))

    # -- the contradiction --------------------------------------------------

    def falsum(self, facts: FrozenSet[Node], todo: Tuple[Node, ...],
               gammas: Tuple, terms: Tuple[Node, ...]) -> _Part:
        """A derivation of ⊥ from ``facts``; raises :class:`_NoProof` if there is none."""
        if self.ctx.budget[0] <= 0:
            raise _NoProof(refuted=False)
        self.ctx.budget[0] -= 1
        for f in todo:                       # the only facts that are new since the last look
            if is_falsum(f):
                return self._cite(f) if f == FALSUM else self._step("⊥E", FALSUM, self._cite(f))
            if Not(f) in facts:
                return self._step("⊥I", FALSUM, self._cite(f), self._cite(Not(f)))
            if isinstance(f, Not):
                if f.formula in facts:
                    return self._step("⊥I", FALSUM, self._cite(f.formula), self._cite(f))
                if is_true_constant(f.formula):
                    truth: _Part = ("rule", "⊤I", f.formula, [], ()), frozenset()
                    return self._step("⊥I", FALSUM, truth, self._cite(f))

        todo = tuple(f for f in todo if not self._is_spent(f, facts))
        universals = tuple(f for f in todo if self._matrix(f) is not None)
        if universals:
            gammas = gammas + universals
            todo = tuple(f for f in todo if f not in universals)
        if not todo:
            return self._instances(facts, gammas, terms)
        f = min(todo, key=self._cost)
        rest = tuple(g for g in todo if g != f)

        def go_on(*derived: Tuple[Node, _Part]) -> _Part:
            """⊥ from the facts and the ``derived`` ones, each on a line of its own."""
            new = tuple(g for g, _ in derived if g not in facts)
            part = self.falsum(facts | set(new), rest + new, gammas, terms)
            for g, how in reversed(derived):
                if g in new:
                    part = self._with(g, how, part)
            return part

        cited = self._cite(f)
        if isinstance(f, And):
            return go_on((f.left, self._step("∧E", f.left, cited)),
                         (f.right, self._step("∧E", f.right, cited)))
        if isinstance(f, Not):
            g = f.formula
            if isinstance(g, Not):
                return go_on((g.formula, self._step("¬E", g.formula, cited)))
            return self._step("⊥I", FALSUM, self.goal(facts, rest, g, gammas, terms), cited)
        if isinstance(f, Or):
            left, uses1 = self._refute(facts, rest, f.left, gammas, terms)
            right, uses2 = self._refute(facts, rest, f.right, gammas, terms)
            return ("orE", ("ref", f), f.left, f.right, left, right, FALSUM), uses1 | uses2 | {f}
        if isinstance(f, Implies):
            antecedent = self.goal(facts, rest, f.left, gammas, terms)
            return go_on((f.right, self._step("→E", f.right, cited, antecedent)))
        if isinstance(f, Iff):
            a, b = f.left, f.right
            if a not in facts and b not in facts:
                return go_on((a, self._left_side(facts, rest, f, gammas, terms)),
                             (b, self._step("↔E", b, cited, self._cite(a))))
            one, other = (a, b) if a in facts else (b, a)
            return go_on((other, self._step("↔E", other, cited, self._cite(one))))
        if not isinstance(f, Quantifier):
            raise _NoProof(refuted=False)    # no rule takes it apart, and it is no literal either
        # ∃x A
        e = self.ctx.fresh_var()
        phi_e = _subst_var(f.formula, f.variable, e)
        body, uses = self._refute(facts, rest, phi_e, gammas, terms + (e,))
        return ("exE", ("ref", f), e, phi_e, body, FALSUM), uses | {f}

    def _left_side(self, facts, rest, f: Iff, gammas, terms) -> _Part:
        """``A`` from ``A ↔ B`` and the facts: assume ``¬A``, get ``¬B`` with it, refute both."""
        a, b = f.left, f.right
        not_a, not_b = Not(a), Not(b)
        inner, uses = self._boxed(
            self._step("⊥I", FALSUM, self._step("↔E", a, self._cite(f), self._cite(b)),
                       self._cite(not_a)), b)
        refuted = self.falsum(facts | {not_a, not_b}, rest + (not_a, not_b), gammas, terms)
        body, uses = self._boxed(self._with(not_b, (("notI", b, inner), uses), refuted), not_a)
        return ("raa", a, body), uses

    @staticmethod
    def _matrix(f: Node):
        """``(variable, body, negated)`` of a fact that says something of every element."""
        if isinstance(f, Quantifier) and _q_kind(f) == "∀":
            return f.variable, f.formula, False
        if isinstance(f, Not):
            denied = f.formula
            if isinstance(denied, Quantifier) and _q_kind(denied) == "∃":
                return denied.variable, denied.formula, True
        return None

    @staticmethod
    def _is_spent(f: Node, facts: FrozenSet[Node]) -> bool:
        """True iff taking the fact ``f`` apart tells nothing new: a literal, a disjunction or
        an implication that another fact already makes true, or the truth constant."""
        core = f.formula if isinstance(f, Not) else f
        if isinstance(core, Atom) or is_falsum(core):
            return True
        if isinstance(f, Or):
            return f.left in facts or f.right in facts
        if isinstance(f, Implies):
            return f.right in facts or Not(f.left) in facts
        if isinstance(f, Iff):
            return ((f.left in facts and f.right in facts)
                    or (Not(f.left) in facts and Not(f.right) in facts))
        return False

    @staticmethod
    def _cost(f: Node) -> int:
        """The rules that open no second branch come first."""
        if isinstance(f, And) or _q_kind(f) == "∃":
            return 0
        if isinstance(f, Not):
            return 0 if isinstance(f.formula, (Not, Or, Implies, Quantifier)) else 1
        return 1

    def _instances(self, facts, gammas, terms) -> _Part:
        """⊥ from new instances of the universal facts, or :class:`_NoProof`."""
        everything = set(terms).union(*(closed_terms(f) for f in facts))
        pool = _in_order(everything)[:self.MAX_TERMS]
        derived: List[Tuple[Node, _Part]] = []
        for f in gammas:
            variable, body, negated = self._matrix(f)
            for t in pool:
                inst = _subst_var(body, variable, t)
                if not negated:
                    new, part = inst, self._step("∀E", inst, self._cite(f), extra=(t,))
                else:
                    new = Not(inst)
                    inner, uses = self._boxed(self._step(
                        "⊥I", FALSUM,
                        self._step("∃I", f.formula, self._cite(inst), extra=(t,)),
                        self._cite(f)), inst)
                    part = ("notI", inst, inner), uses
                if new not in facts and all(new != g for g, _ in derived):
                    derived.append((new, part))
        if not derived:
            # Every universal has been asked about every term: with the terms for elements
            # the branch is a countermodel, unless the pool was cut.
            raise _NoProof(refuted=len(everything) <= self.MAX_TERMS)
        if self.rounds <= 0:
            raise _NoProof(refuted=False)
        instances = tuple(g for g, _ in derived)
        self.rounds -= 1
        try:
            part = self.falsum(facts | set(instances), instances, gammas, terms)
        finally:
            self.rounds += 1
        for g, how in reversed(derived):
            part = self._with(g, how, part)
        return part


def _systematic_proof(premises: List[Node], goal: Node,
                      rounds: int) -> Tuple[Optional[Deriv], bool]:
    """``(derivation, refuted)``: the systematic derivation of ``goal`` from ``premises``, or
    None; ``refuted`` says that there is none because the search ended in a countermodel, and
    not because it reached its bound of ``rounds`` rounds of instantiation or of steps."""
    ctx = _Search(premises, goal, rounds)
    todo = tuple(dict.fromkeys(premises))
    try:
        part = _Systematic(ctx, rounds).goal(frozenset(todo), todo, goal, (),
                                             tuple(ctx.base_terms))
        return part[0], False
    except _NoProof as stopped:
        return None, stopped.refuted


# ---------------------------------------------------------------------------
# Assembly: abstract derivation -> a numbered Fitch Proof
# ---------------------------------------------------------------------------

class _Asm:
    """Mutable assembly context: a shared line counter + the in-scope fact→line map."""

    def __init__(self, counter: List[int], available: Dict[Node, int]):
        self.counter = counter
        self.available = available
        self.out: List = []

    def fresh(self) -> int:
        self.counter[0] += 1
        return self.counter[0]


def _emit(deriv: Deriv, asm: "_Asm") -> int:
    """Emit the lines for ``deriv`` into ``asm`` and return the line number of its result."""
    while deriv[0] == "let":
        _, formula, how, deriv = deriv
        if formula not in asm.available:
            asm.available[formula] = _emit(how, asm)
    tag = deriv[0]

    if tag == "ref":
        return asm.available[deriv[1]]

    if tag == "rule":
        _, rule, formula, subs, extra = deriv
        if formula in asm.available:
            return asm.available[formula]
        cites = [_emit(s, asm) for s in subs]
        num = asm.fresh()
        asm.out.append(line(num, formula, rule, *cites, extra=extra))
        asm.available[formula] = num
        return num

    if tag == "impI":
        _, ante, cons, body = deriv
        span = _emit_box(asm, ante, None, body, cons)
        num = asm.fresh()
        asm.out.append(line(num, Implies(ante, cons), "→I", span))
        asm.available[Implies(ante, cons)] = num
        return num

    if tag == "notI":
        _, phi, body = deriv
        span = _emit_box(asm, phi, None, body, FALSUM)
        num = asm.fresh()
        asm.out.append(line(num, Not(phi), "¬I", span))
        asm.available[Not(phi)] = num
        return num

    if tag == "raa":
        _, goal, body = deriv
        span = _emit_box(asm, Not(goal), None, body, FALSUM)
        num = asm.fresh()
        asm.out.append(line(num, goal, "RAA", span))
        asm.available[goal] = num
        return num

    if tag == "iffI":
        _, a, b, body1, body2 = deriv
        span1 = _emit_box(asm, a, None, body1, b)
        span2 = _emit_box(asm, b, None, body2, a)
        num = asm.fresh()
        asm.out.append(line(num, Iff(a, b), "↔I", span1, span2))
        asm.available[Iff(a, b)] = num
        return num

    if tag == "orE":
        _, disj_deriv, a, b, body1, body2, goal = deriv
        disj_line = _emit(disj_deriv, asm)
        span1 = _emit_box(asm, a, None, body1, goal)
        span2 = _emit_box(asm, b, None, body2, goal)
        num = asm.fresh()
        asm.out.append(line(num, goal, "∨E", disj_line, span1, span2))
        asm.available[goal] = num
        return num

    if tag == "allI":
        _, x, phi, e, body = deriv
        phi_e = _subst_var(phi, x, e)
        span = _emit_box(asm, None, e, body, phi_e)
        num = asm.fresh()
        asm.out.append(line(num, Quantifier("∀", x, phi), "∀I", span))
        asm.available[Quantifier("∀", x, phi)] = num
        return num

    if tag == "exE":
        _, ex_deriv, e, phi_e, body, goal = deriv
        ex_line = _emit(ex_deriv, asm)
        span = _emit_box(asm, phi_e, e, body, goal)
        num = asm.fresh()
        asm.out.append(line(num, goal, "∃E", ex_line, span))
        asm.available[goal] = num
        return num

    raise AssertionError(f"unknown derivation tag {tag!r}")


def _emit_box(asm: "_Asm", assumption: Optional[Node], flag_var: Optional[Variable],
              body: Deriv, body_goal: Node) -> Tuple[int, int]:
    """Emit a subproof box and append it to ``asm.out``; return its (start, end) span."""
    child = _Asm(asm.counter, dict(asm.available))
    head_num = child.fresh()
    if assumption is None:
        assert flag_var is not None
        head = flag(head_num, flag_var)            # ∀I: pure eigenvariable box
    else:
        head = assume(head_num, assumption)         # →I/¬I/RAA/∨E/↔I (and ∃E, with a flag)
        child.available[assumption] = head_num

    result = _emit(body, child)
    # The box's last line must be body_goal; if it is not, reiterate it.
    if not (child.out and isinstance(child.out[-1], Line)
            and child.out[-1].formula == body_goal):
        rnum = child.fresh()
        child.out.append(line(rnum, body_goal, "Reit", result))

    end_num = child.counter[0]
    box = Subproof(assumption=head, body=tuple(child.out), flag=flag_var)
    asm.out.append(box)
    return (head_num, end_num)


def _assemble(premises: List[Node], goal: Node, deriv: Deriv) -> Proof:
    """Turn an abstract derivation into a numbered :class:`Proof`."""
    premise_lines = [premise(i, f) for i, f in enumerate(premises, start=1)]
    available: Dict[Node, int] = {}
    for i, f in enumerate(premises, start=1):
        available.setdefault(f, i)
    counter = [len(premises)]
    asm = _Asm(counter, available)
    result = _emit(deriv, asm)
    # Ensure the proof's last top-level line is the goal.
    if not (asm.out and isinstance(asm.out[-1], Line) and asm.out[-1].formula == goal):
        num = asm.fresh()
        asm.out.append(line(num, goal, "Reit", result))
    return Proof(premises=tuple(premise_lines), steps=tuple(asm.out), logic="fol")


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------

def _in_the_rules_language(node: Node) -> Node:
    """``node`` without the two symbols the rule table has no rule for: ``A ⊕ B`` is
    ``(A ∨ B) ∧ ¬(A ∧ B)`` and ``s ≠ t`` is ``¬(s = t)``."""
    node = node.map_children(_in_the_rules_language)
    if isinstance(node, Xor):
        return And(Or(node.left, node.right), Not(And(node.left, node.right)))
    if isinstance(node, Atom) and node.predicate == "≠" and len(node.args) == 2:
        return Not(Atom("=", node.args))
    return node


@time_limited
def find_fitch_proof(premises, conclusion: Node, max_depth: int = 8) -> Optional[Proof]:
    """Search for a Fitch proof of ``premises ⊢ conclusion``; return it or ``None``.

    The returned proof is re-validated by ``check_proof`` before it is handed back,
    so the result is always a genuinely valid proof (or ``None``). The search is complete
    for the propositional fragment: whatever ``max_depth`` is, a propositional entailment
    that holds gets a proof, unless the step budget runs out (the number of steps can be
    exponential in the size of the problem). An atom is an opaque letter there, so what
    follows from the meaning of ``=`` alone is not found. First-order provability is
    undecidable: ``max_depth`` bounds the depth of the goal-directed search and the rounds
    in which quantifiers are instantiated, and ``None`` means "no proof found within
    ``max_depth``", never "not a theorem". A formula nested deeper than the interpreter's
    recursion limit lets the search walk is a bound too and gives ``None``.

    Some input is reduced up front to what the rules speak of, and the returned proof then
    derives the reduced formula from the reduced premises: ``Contrast`` to ``∧``, ``Count``
    to the distinct-witnesses expansion, ``A ⊕ B`` to ``(A ∨ B) ∧ ¬(A ∧ B)``, ``s ≠ t`` to
    ``¬(s = t)``. Many-sorted input is read through its guard image, with the sort axioms as
    further premises, exactly as :func:`~unicode_logic_kit.atp.tableau.tableau_closed` reads
    it. A MODAL input is rejected with a pointer — this search has
    no modal rules, and silently treating a modal operator as an opaque atom
    used to return a misleading ``None`` for valid entailments like
    ``□(P→Q), □P ⊢ □Q``; :func:`fitch_prove` / :func:`is_valid_fitch` instead
    route modal input to the modal tableau automatically.

    Raises:
        NotImplementedError: on modal/temporal/hybrid/counterfactual input, and on
            substructural (ILL/Lambek), team-semantic, second-order, or Łukasiewicz
            input — each with a pointer at its own decision procedure (an opaque-atom
            treatment would silently return None for genuine theorems like the
            ILL axiom ``A ⊸ A``).
    """
    from ..fol._msfl_nodes import _reduce_nl_nodes
    from .modal_tableau import has_modal
    from .tableau import _reject_exotic, _lower_sorted
    problem = list(premises) + [conclusion]
    try:
        _reject_exotic(problem, "find_fitch_proof")
        modal = any(has_modal(f) for f in problem)
    except RecursionError:
        return None
    if modal:
        raise NotImplementedError(
            "find_fitch_proof: no proof search over the modal natural-deduction "
            "rules (a modal operator treated as an opaque atom would silently "
            "yield None for valid modal entailments). Decide validity with "
            "fitch_prove / is_valid_fitch (which route to the modal tableau), or "
            "check a hand-written modal Fitch proof with check_proof.")
    try:
        lowered = _lower_sorted(problem)     # the images of the problem, then the sort axioms
        images = [_canon_q(_in_the_rules_language(_reduce_nl_nodes(f))) for f in lowered]
        goal = images.pop(len(problem) - 1)
        return _find(images, goal, max_depth)
    except RecursionError:
        return None


def _find(premises: List[Node], goal: Node, max_depth: int) -> Optional[Proof]:
    """The two searches of :func:`find_fitch_proof` on a problem in the rules' language."""
    def checked(deriv: Optional[Deriv]) -> Optional[Proof]:
        if deriv is None:
            return None
        proof = _assemble(premises, goal, deriv)
        return proof if verify_proof(proof).ok else None

    derivation, refuted = _systematic_proof(premises, goal, max_depth)
    if refuted:
        return None
    in_hand = checked(derivation)
    base = {p: ("ref", p) for p in premises}
    # Iterative deepening: try increasing depth bounds so a shallow proof is found
    # before the search explores deep, fruitless branches. Each level gets a fresh
    # step budget and eigenvariable counter.
    steps = _ATTEMPT_STEPS if in_hand is None else _POLISH_STEPS
    for depth in range(1, max_depth + 1):
        ctx = _Search(premises, goal, depth, steps)
        proof = checked(_search(base, goal, depth, ctx, ctx.base_terms))
        if proof is not None:
            return proof
    return in_hand


@time_limited
def fitch_prove(premises, conclusion: Node, max_depth: int = 8) -> bool:
    """Return True iff ``premises ⊢ conclusion`` is established (sound, bounded).

    Classical input is decided by the Fitch proof search. MODAL input is routed
    to the modal tableau's local consequence over the system **K**
    (:func:`~unicode_logic_kit.atp.modal_tableau.modal_prove`) — previously a
    modal operator was treated as an opaque atom and e.g. the K-axiom instance
    ``□(P→Q), □P ⊢ □Q`` silently came back False. Either path is sound: a True
    is a verified Fitch proof or a closed modal tableau.
    """
    from .modal_tableau import has_modal, modal_prove
    from .tableau import _reject_exotic
    premises = list(premises)
    # Substructural / team / SO / fuzzy input must not degrade to "opaque atom →
    # silent False" (the exact bug class the modal routing below already fixed:
    # is_valid_fitch(A ⊸ A) returned False for a genuine ILL theorem).
    _reject_exotic(premises + [conclusion], "fitch_prove")
    if any(has_modal(f) for f in premises + [conclusion]):
        return modal_prove(premises, conclusion)
    return find_fitch_proof(premises, conclusion, max_depth) is not None


@time_limited
def is_valid_fitch(formula: Node, max_depth: int = 8) -> bool:
    """Return True iff ``formula`` is provable from no premises (a found-theorem check).

    Modal input is decided by the modal tableau over **K** (see
    :func:`fitch_prove`); classical input by the Fitch search.
    """
    return fitch_prove([], formula, max_depth)
