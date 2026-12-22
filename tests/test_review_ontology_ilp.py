"""The two ends of an ILP task: which Prolog predicates it may write, and which clause is a
formula about one structure.

The coverage of a clause is computed here by a small evaluator that calls the goals from
left to right as Prolog does (SLDNF over ground facts), written for this file and sharing
no code with the reader it checks.
"""

import itertools

import pytest

from unicode_logic_kit.fol.prolog_input import PrologParsingError
from unicode_logic_kit.ilp import Example, IlpEncodingError, IlpTask, clause_to_formula
from unicode_logic_kit.semantics import FiniteStructure
from unicode_logic_kit.semantics.model_eval import evaluate


def structure(**extensions):
    """A structure over {a, b}: ``p="a"`` is P = {a}, ``r="ab"`` with arity 2 is {(a, b)}."""
    symbols = {}
    for name, rows in extensions.items():
        arity = len(rows[0]) if rows else 1
        symbols[(name, arity)] = [tuple(row) for row in rows]
    return FiniteStructure(domain=("a", "b"), extensions=symbols)


def task(target="t", **options):
    """m1 (positive) has n = {a}, o = {b}; m2 (negative) has n = {}, o = {a, b}."""
    return IlpTask(target, [Example("m1", structure(n=["a"], o=["b"], r=["ab"]), True),
                            Example("m2", structure(n=[], o=["a", "b"], r=["ba"]), False)], **options)


# --------------------------------------------------------------------------- #
# Prolog, in fifteen lines: facts of both examples, goals from left to right.
# --------------------------------------------------------------------------- #

FACTS = {("atom_in", "m1", "m1_a"), ("atom_in", "m1", "m1_b"), ("atom_in", "m2", "m2_a"), ("atom_in", "m2", "m2_b"),
         ("n", "m1_a"), ("o", "m1_b"), ("o", "m2_a"), ("o", "m2_b"), ("r", "m1_a", "m1_b"), ("r", "m2_b", "m2_a")}


def solve(goals, binding):
    """The bindings under which the goals succeed. A goal is ("p", args...), ("\\\\+", goal) or
    (";", goals, goals); an argument in upper case is a variable."""
    if not goals:
        yield binding
        return
    goal, rest = goals[0], goals[1:]
    if goal[0] == "\\+":
        if not any(True for _ in solve([goal[1]], binding)):
            yield from solve(rest, binding)
        return
    if goal[0] == ";":
        for branch in goal[1:]:
            for after in solve(branch, binding):
                yield from solve(rest, after)
        return
    for fact in sorted(FACTS):
        extended = dict(binding)
        if fact[0] == goal[0] and len(fact) == len(goal) and all(
                (extended.setdefault(arg, value) if arg[0].isupper() else arg) == value
                for arg, value in zip(goal[1:], fact[1:])):
            yield from solve(rest, extended)


def covered(goals):
    return [m for m in ("m1", "m2") if any(True for _ in solve(goals, {"A": m}))]


def text(goals):
    def one(goal):
        if goal[0] == "\\+":
            return "\\+ " + one(goal[1])
        if goal[0] == ";":
            return "(" + " ; ".join(", ".join(map(one, branch)) for branch in goal[1:]) + ")"
        return f"{goal[0]}({','.join(goal[1:])})"
    return "t(A) :- " + ", ".join(map(one, goals)) + "."


def true_in(formula):
    structures = {e.atom: e.structure for e in task().examples}
    return [m for m, s in structures.items() if evaluate(formula, s)]


IN, N, O, NOT_N, NOT_O = ("atom_in", "A", "B"), ("n", "B"), ("o", "B"), ("\\+", ("n", "B")), ("\\+", ("o", "B"))


def read(goals):
    return clause_to_formula(text(goals), predicates=["n", "o", "r"], negation_as_failure="classical")


# --------------------------------------------------------------------------- #
# A membership atom is dropped only when it says nothing.
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("extra, covers", [
    (("atom_in", "A", "m1_a"), ["m1"]),       # holds of the example m1 alone
    (("atom_in", "A", "A"), []),              # no example is an individual of itself
])
def test_a_membership_atom_that_restricts_the_examples_is_refused(extra, covers):
    # Without it the clause covers both examples, since both have an o; with it, fewer. The
    # formula ∃b o(b) is true in both, so it is not what the clause says.
    assert covered([IN, O]) == ["m1", "m2"] == true_in(read([IN, O]))
    for goals in ([extra, IN, O], [IN, extra, O], [IN, O, extra]):
        assert covered(goals) == covers
        with pytest.raises(IlpEncodingError, match="individual"):
            read(goals)


@pytest.mark.parametrize("clause", [
    "t(A) :- atom_in(A,f(B)), atom_in(A,B), n(B).", "t(A) :- atom_in(A,7), atom_in(A,B), n(B).",
    "t(A) :- atom_in(A,m1_a), n(m1_a).",
])
def test_no_term_but_a_variable_is_an_individual(clause):
    with pytest.raises(IlpEncodingError, match="is not a variable"):
        clause_to_formula(clause)


def test_two_membership_atoms_are_two_individuals():
    # atom_in(A, B), atom_in(A, C), r(B, C): some two individuals of the example are related.
    goals = [IN, ("atom_in", "A", "C"), ("r", "B", "C")]
    assert covered(goals) == ["m1", "m2"] == true_in(read(goals))


# --------------------------------------------------------------------------- #
# A negated goal comes after the goal that binds its variable.
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("goals, covers", [
    # some example has an n (m1), so \+ n(B) with B open fails for every example; read as
    # ∃b ¬n(b) the clause would be true in both, which have a b that is no n
    ([NOT_N, IN], []), ([NOT_N, IN, O], []), ([NOT_O, N, IN], []),
    # one branch of the disjunction binds C, the other does not
    ([IN, (";", [("n", "C")], [O]), ("\\+", ("n", "C")), ("r", "B", "C")], []),
    # m2 has r(b, a) and no r(a, _): with B = a the first branch holds, then o(b) and r(b, a)
    ([IN, (";", [("\\+", ("r", "B", "C"))], [N]), ("o", "C"), ("r", "C", "B")], ["m2"]),
])
def test_a_negated_goal_before_its_binding_goal_is_refused(goals, covers):
    assert covered(goals) == covers
    with pytest.raises((IlpEncodingError, PrologParsingError)):
        read(goals)


@pytest.mark.parametrize("goals", [
    [IN, NOT_N], [IN, NOT_N, O], [IN, O, NOT_N], [O, NOT_N, IN], [N, IN, NOT_O],
    [IN, ("r", "B", "C"), ("\\+", ("n", "C"))], [("r", "B", "C"), ("\\+", ("r", "C", "B")), IN],
    [IN, (";", [N], [O]), NOT_O], [IN, (";", [NOT_N], [NOT_O])],
])
def test_a_negated_goal_after_its_binding_goal_is_the_formula(goals):
    # Every example has individuals, so m1 and m2 are covered or not by what the clause says
    # of them: the two routes have to agree, and they do so for every order that is read.
    assert true_in(read(goals)) == covered(goals)


def test_every_order_of_the_goals_is_read_rightly_or_refused():
    verdicts = set()
    for goals in itertools.permutations([IN, O, ("r", "B", "C"), ("\\+", ("n", "C"))]):
        try:
            formula = read(list(goals))
        except (IlpEncodingError, PrologParsingError):
            verdicts.add("refused")
            assert goals.index(("\\+", ("n", "C"))) < goals.index(("r", "B", "C"))
            continue
        verdicts.add("read")
        assert true_in(formula) == covered(list(goals))
    assert verdicts == {"refused", "read"}


# --------------------------------------------------------------------------- #
# One Prolog program, one namespace of (name, arity).
# --------------------------------------------------------------------------- #

def vocabulary_task(*symbols, target="t", **options):
    """A task whose structures interpret ``symbols`` (name, arity) and n/1."""
    def one(rows):
        return FiniteStructure(domain=("a",), extensions={
            ("n", 1): [("a",)], **{(name, arity): [("a",) * arity] * rows for name, arity in symbols}})
    return IlpTask(target, [Example("m1", one(1), True), Example("m2", one(0), False)], **options)


CLASHES = [
    ("Atom", 1), ("Integer", 1), ("Number", 1), ("Var", 1), ("atom", 1), ("Length", 2), ("Arg", 3),   # built-ins
    ("T", 1), ("t", 1),                          # the target
    ("Pos", 1), ("neg", 1),                      # the examples file: pos(t(m1)).
]


@pytest.mark.parametrize("name, arity", CLASHES)
def test_a_symbol_whose_prolog_name_is_taken_is_refused_or_left_out(name, arity):
    folded = name[0].lower() + name[1:]
    with pytest.raises(IlpEncodingError, match=f"{name}/{arity} would be written {folded}/{arity}"):
        vocabulary_task((name, arity), body_predicates=[("n", 1), (name, arity)])
    inferred = vocabulary_task((name, arity))
    assert inferred.body_predicates == (("n", 1),)
    ((key, reason),) = inferred.excluded_predicates
    assert key == (name, arity) and f"{folded}/{arity}" in reason
    # and nothing about it is in the files, the comment that says so apart
    facts = [line for line in inferred.background_text().splitlines() if not line.startswith("%")]
    assert not any(line.startswith(f"{folded}(") or f" {folded}/{arity}." in line for line in facts)


@pytest.mark.parametrize("name, arity", [("Atom", 2), ("Integer", 3), ("Length", 1), ("T", 2), ("Pos", 2), ("Ring", 1)])
def test_the_same_name_with_another_number_of_arguments_is_another_predicate(name, arity):
    offered = vocabulary_task((name, arity))
    folded = name[0].lower() + name[1:]
    assert (name, arity) in offered.body_predicates and offered.excluded_predicates == ()
    assert f"{folded}({','.join(['m1_a'] * arity)})." in offered.background_text().splitlines()


@pytest.mark.parametrize("target", ["Atom", "integer", "pos", "Neg"])
def test_the_target_needs_a_free_name_too(target):
    with pytest.raises(IlpEncodingError, match="the target predicate .* would be written"):
        vocabulary_task(target=target)


def test_the_membership_predicate_needs_a_free_name_too():
    # length/2 is Prolog's; part/2 is not
    with pytest.raises(IlpEncodingError, match="the membership predicate 'length' would be written length/2"):
        vocabulary_task(membership="length")
    assert vocabulary_task(membership="part").background_text().count("part(m1,m1_a).") == 1
