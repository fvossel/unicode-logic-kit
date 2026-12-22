"""Shared "out-of-scope node" rejection helpers for the two-valued modal back-ends.

The Kripke evaluator (:mod:`kripke`) and the standard translation
(:mod:`..fol.modal_translation`) are two-valued. Łukasiewicz (fuzzy) operators
and lambda-calculus nodes are out of scope there and are rejected uniformly here
with a clear NotImplementedError, so the message wording stays consistent across
the two modules. (The graded evaluator :mod:`fuzzy_kripke`, which reads the
Łukasiewicz operators, shares the lambda refusal.)

An **equality atom** (``a = b`` / ``a ≠ b``) is out of scope for every route
that has no TERM semantics, and :func:`reject_equality` is the one place that
says so: a propositional route reads an atom as a world-relative proposition
keyed by its rendered form, so ``=`` could only be an uninterpreted relation
there, and silently treating identity as one is the kind of approximation this
kit refuses. The propositional modal tableau (:mod:`..atp.modal_tableau`) and the
intuitionistic GMT embedding (:mod:`..hol.intuitionistic`) share it; the message
is parameterised by the route it speaks for.

An atom that holds a **cardinality term** (``|{x : P(x)}| ≥ 2``) is out of scope for
the same routes: its truth is fixed by the formula inside it and by the domain it
counts over, so it is no letter of its own (``|{x : P(x)}| ≥ 0`` holds everywhere,
and ``|{x : P(x)}| ≥ 2`` and ``|{y : P(y)}| ≥ 2`` are one statement with two texts).
:func:`reject_cardinality` is the refusal, and the whole-tree scan
:func:`reject_equality_in` makes both.
"""

from typing import NoReturn, Type, TypeGuard

from ..fol.nodes import Atom, Cardinality, Node, SortedCardinality
from ..fol._msfl_nodes import (
    LukNegation, WeakConjunction, WeakDisjunction,
    StrongConjunction, StrongDisjunction,
    LukImplication, LukEquivalence,
    LambdaVar, Lambda, Application,
)

# Łukasiewicz (fuzzy) node types — no two-valued modal interpretation in v1.
FUZZY_TYPES = (
    LukNegation, WeakConjunction, WeakDisjunction,
    StrongConjunction, StrongDisjunction,
    LukImplication, LukEquivalence,
)

# Lambda-calculus node types — must be eliminated before any modal back-end.
LAMBDA_TYPES = (LambdaVar, Lambda, Application)


def reject_fuzzy(formula: Node, caller: str) -> NoReturn:
    """Reject a Łukasiewicz node: this route is two-valued."""
    raise NotImplementedError(
        f"{caller}: Łukasiewicz node {type(formula).__name__} is not supported — "
        "this route is two-valued. A fuzzy modal formula has a degree at a world of "
        "a fuzzy Kripke model: semantics.fuzzy_kripke.satisfies_fuzzy_modal evaluates "
        "it, and atp.z3_fuzzy_kripke.fuzzy_modal_search looks for a countermodel."
    )


def reject_lambda(formula: Node, caller: str) -> NoReturn:
    """Reject a lambda node: beta-reduce / lambda-eliminate before modal work."""
    raise NotImplementedError(
        f"{caller}: lambda node {type(formula).__name__} is not supported — "
        "beta-reduce and lambda-eliminate the formula first."
    )


#: The two spellings the kit gives identity atoms (``a = b`` parses to
#: ``Atom("=", (a, b))``, ``a ≠ b`` to ``Atom("≠", (a, b))``). Refused by NAME,
#: whatever the arity: a propositional route has no term semantics to give either
#: of them a meaning, so the arity of the atom does not matter to the refusal.
EQUALITY_PREDICATES = ("=", "≠")

#: How the Kripke evaluator reads an atom, and so why it cannot read identity.
_KRIPKE_ROUTE = "the propositional Kripke evaluator"
_KRIPKE_ATOM_READING = ("an atom is looked up by its rendered key in a world's "
                        "valuation")

#: What goes wrong if the route reads the atom anyway. The default is the
#: propositional routes': they key an atom by its rendered form, so identity
#: becomes an unconstrained letter. A route whose failure is a DIFFERENT one
#: passes its own ``consequence`` — identity at a property type, for instance,
#: is not an unconstrained letter but a question with several answers.
_KRIPKE_CONSEQUENCE = ("so it would read the identity as an uninterpreted "
                       "proposition and answer wrongly, e.g. 'a = a' false")

#: Where identity IS decided: the first-order modal embedding, which reads ``=`` as
#: RIGID identity over the object domain (``fol.qml``'s "Equality is rigid").
_QML_POINTER = ("Decide equality with unicode_logic_kit.fol.qml.qml_is_valid "
                "(quantified modal logic, where '=' is rigid identity over the "
                "object domain) or another first-order route, not here.")


def is_equality_atom(node: Node) -> TypeGuard[Atom]:
    """True iff ``node`` is an equality / disequality atom (``=`` / ``≠``).

    A ``TypeGuard`` rather than a plain ``bool`` so a caller that has checked
    it may read ``.predicate`` without a second ``isinstance``: the one place
    that decides what counts as identity stays this function.
    """
    return isinstance(node, Atom) and node.predicate in EQUALITY_PREDICATES


def reject_equality(node: Node, caller: str, route: str = _KRIPKE_ROUTE, *,
                    atom_reading: str = _KRIPKE_ATOM_READING,
                    consequence: str = _KRIPKE_CONSEQUENCE,
                    instead: str = _QML_POINTER,
                    error: Type[Exception] = NotImplementedError) -> None:
    """Refuse, by name, ``node`` if it is an equality / disequality atom.

    Same shape as :func:`reject_fuzzy` / :func:`reject_lambda` (a
    ``NotImplementedError`` that starts ``"<caller>: …"`` and says what to use
    instead), but CHECK-AND-RAISE rather than raise-only: a caller applies it to
    EVERY node of the formula and it returns ``None`` on anything that is not an
    identity atom. See :func:`reject_equality_in` for the whole-tree form.

    It is never left to evaluation reaching an ``Atom``. A lazy check would be
    skipped wherever a route short-circuits or is vacuous — a dead end under a
    ``□``, a branch that closes on an unrelated contradiction, an ``∨`` whose left
    side already holds — and the verdict would then not have looked at the atom at
    all. Scan the whole tree at the entry point instead.

    ``route`` names the route the refusal speaks for (it completes "equality is not
    interpreted by …"), ``atom_reading`` says in a clause how that route reads an
    atom (why it cannot read identity), ``consequence`` says what goes wrong if it
    reads the atom anyway, and ``instead`` is the sentence that points elsewhere.
    The defaults are the Kripke evaluator's, so a caller that passes only ``node``
    and ``caller`` gets exactly its message. ``consequence`` is separate from
    ``atom_reading`` because the two are not the same claim: a propositional route
    reads an atom by its rendered key AND therefore gets 'a = a' false, while a
    route refusing identity at a PROPERTY type would not get that wrong — it has
    no single right answer to give. ``error`` is the exception class, for a route
    whose callers already handle another one for the input it refuses.
    """
    if not is_equality_atom(node):
        return
    kind = "equality" if node.predicate == "=" else "disequality"
    raise error(
        f"{caller}: the {kind} atom {node.to_unicode_str()!r} "
        f"({node.predicate!r}) is refused by name — equality is not "
        f"interpreted by {route}. It has no term "
        f"semantics ({atom_reading}), {consequence}. "
        f"{instead}"
    )


def holds_cardinality(node: Node) -> TypeGuard[Atom]:
    """True iff ``node`` is an atom with a cardinality term (sorted or not) in an argument.

    A cardinality inside a compound term (``f(|{x : P(x)}|)``) counts too: wherever it
    stands, the atom's truth depends on the formula inside it.
    """
    return isinstance(node, Atom) and any(
        isinstance(term, (Cardinality, SortedCardinality))
        for argument in node.args for term in argument.walk())


def reject_cardinality(node: Node, caller: str, route: str = _KRIPKE_ROUTE, *,
                       error: Type[Exception] = NotImplementedError) -> None:
    """Refuse, by name, ``node`` if it is an atom that holds a cardinality term.

    Check-and-raise like :func:`reject_equality`, and for the same reason: a route that
    names an atom by its text would read ``|{x : P(x)}| ≥ 2`` as a letter unrelated to
    ``P``, to ``|{y : P(y)}| ≥ 2`` and to ``|{x : P(x)}| ≥ 1``.
    """
    if not holds_cardinality(node):
        return
    raise error(
        f"{caller}: the atom {node.to_unicode_str()!r} is refused by name — it holds a "
        f"cardinality term, which counts the individuals that satisfy a formula, and "
        f"cardinality is not interpreted by {route}. Read as a letter of its own it would "
        f"be unrelated to the atoms it counts, and the answer wrong, e.g. "
        f"'|{{x : P(x)}}| ≥ 0' false. Evaluate it where there is a domain to count over: "
        f"semantics.tarski.satisfies in a structure, semantics.kripke.satisfies_modal in a "
        f"Kripke model with a domain."
    )


def reject_equality_in(formula: Node, caller: str, route: str = _KRIPKE_ROUTE, *,
                       atom_reading: str = _KRIPKE_ATOM_READING,
                       consequence: str = _KRIPKE_CONSEQUENCE,
                       instead: str = _QML_POINTER,
                       error: Type[Exception] = NotImplementedError) -> None:
    """:func:`reject_equality` and :func:`reject_cardinality` on every node of ``formula``.

    The whole-tree scan of a route that names an atom by its text: the atoms whose truth is
    fixed by something other than a valuation (identity, and a comparison of the size of a
    set) are refused by name, every other atom is a letter.

    ``Node.walk`` is generic over the node's fields, so the scan reaches into
    every operator's sub-formula — the body of a modality, both sides of a
    connective, a quantifier's matrix, an announcement and its body, the group
    and agent terms — without this module naming any of them.
    """
    for node in formula.walk():
        reject_cardinality(node, caller, route, error=error)
        reject_equality(node, caller, route, atom_reading=atom_reading,
                        consequence=consequence, instead=instead, error=error)
