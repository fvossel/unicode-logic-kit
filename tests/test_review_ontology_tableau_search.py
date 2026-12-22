"""The search of the description-logic tableau: how deep it goes, what it does first,
and what it reads its vocabulary from.

Every verdict below is derived by hand in a comment; no other reasoner is asked.
"""

import inspect
import itertools
import random
import sys

import pytest

import unicode_logic_kit.dl as dl
from unicode_logic_kit.dl import tableau
from unicode_logic_kit.dl import (
    ABox, And, Atomic, AtLeast, AtMost, Bottom, Exists, ForAll, Not, Or, TBox, Top,
)

P, F, M = Atomic("Person"), Atomic("Female"), Atomic("Male")


@pytest.fixture
def shallow_stack():
    """100 interpreter frames beyond the test itself, and no more."""
    before = sys.getrecursionlimit()
    sys.setrecursionlimit(len(inspect.stack(0)) + 100)
    yield
    sys.setrecursionlimit(before)


# --------------------------------------------------------------------------- #
# The number of choices on a branch is no matter of the interpreter's stack.
# --------------------------------------------------------------------------- #

def _many_disjunctions():
    # C_i ⊑ D_i for 20 i, and 12 individuals: 240 disjunctions ¬C_i ⊔ D_i. Put every
    # individual into every D_i: all axioms hold, so the knowledge base is consistent.
    tbox, abox = TBox(), ABox()
    for i in range(20):
        tbox.add(Atomic(f"C{i}"), Atomic(f"D{i}"))
    for i in range(12):
        abox.assert_concept(f"i{i}", Atomic("C0"))
    return abox, tbox


def _many_undecided_neighbours():
    # a has 150 successors nobody says anything about, and at most 200 of them are in A:
    # no two are known to differ, and 150 ≤ 200 anyway, so there is a model. The search
    # has to decide A or ¬A for each of the 150.
    abox = ABox().assert_concept("a", AtMost(200, "r", Atomic("A")))
    for i in range(150):
        abox.assert_role("a", f"b{i}", "r")
    return abox, TBox()


def _many_merges():
    # a has 130 named successors and at most one: nothing says that two of the names
    # denote different elements, so all of them denote one, and the ABox is consistent.
    abox = ABox().assert_concept("a", AtMost(1, "r", Top()))
    for i in range(130):
        abox.assert_role("a", f"b{i}", "r")
    return abox, TBox()


@pytest.mark.parametrize("build", [_many_disjunctions, _many_undecided_neighbours, _many_merges])
def test_more_choices_than_stack_frames_are_no_obstacle(build, shallow_stack):
    abox, tbox = build()
    assert dl.abox_consistent(abox, tbox) is True


def test_a_choice_far_down_is_still_taken_back(shallow_stack):
    # 150 successors of a, each in A ⊔ B, none in A (∀r.¬A), and the last one not in B
    # either: that one has no alternative left, so the ABox is inconsistent. Without the
    # last assertion every successor is in B and it is consistent.
    abox = ABox().assert_concept("a", ForAll("r", Not(Atomic("A"))))
    for i in range(150):
        abox.assert_role("a", f"b{i:03}", "r")
        abox.assert_concept(f"b{i:03}", Or(Atomic("A"), Atomic("B")))
    assert dl.abox_consistent(abox) is True
    assert dl.abox_consistent(abox.assert_concept("b149", Not(Atomic("B")))) is False


def test_the_disjointness_of_47_classes_leaves_each_of_them_satisfiable():
    # An element that is in C0 and in no other of the classes satisfies all
    # 47·46/2 = 1081 inclusions C_i ⊓ C_j ⊑ ⊥; one in C0 and C1 violates the first.
    names = " ".join(f"C{i}" for i in range(47))
    tbox, _ = dl.parse_owl_functional(f"Ontology(DisjointClasses({names}))")
    assert len(tbox.inclusions) == 1081
    assert dl.concept_satisfiable(Atomic("C0"), tbox) is True
    assert dl.concept_satisfiable(And(Atomic("C0"), Atomic("C1")), tbox) is False


def test_going_back_restores_a_branch_exactly():
    # What a choice point keeps is the SIZE of the branch; everything added after it has
    # to go, and what was there has to stay in its order.
    branch = tableau._Branch()
    branch.add_node("a")
    branch.label["a"].update([Atomic("A"), Atomic("B")])
    first = branch.fresh()
    branch.edges.add(("a", "r", first))
    size = branch.size()

    second, third = branch.fresh(), branch.fresh()
    branch.label["a"].add(Atomic("C"))
    branch.label[first].add(Atomic("D"))
    branch.edges.add(("a", "s", second))
    branch.mark_distinct(second, third)
    assert branch.successors("a") == [("r", first), ("s", second)]
    assert branch.partners(second) == {third}

    branch.shrink(size)
    assert branch.order == ["a", first] and list(branch.label) == ["a", first]
    assert list(branch.label["a"]) == [Atomic("A"), Atomic("B")]
    assert list(branch.label[first]) == []
    assert list(branch.edges) == [("a", "r", first)] and branch.distinct == set()
    assert branch.successors("a") == [("r", first)] and branch.partners(second) == set()
    assert branch.fresh() == second                       # the numbering goes on where it was


# --------------------------------------------------------------------------- #
# A node's own restrictions come before anything a younger node leaves open.
# --------------------------------------------------------------------------- #

def _people(independent):
    """Person ⊑ ∃hasParent.Person, hasMother functional, and ``independent`` axioms
    Person ⊑ X_i ⊔ Y_i that have nothing to do with either."""
    tbox = TBox().add(P, Exists("hasParent", P)).add_functional_role("hasMother")
    for i in range(independent):
        tbox.add(P, Or(Atomic(f"X{i}"), Atomic(f"Y{i}")))
    return tbox


@pytest.mark.parametrize("independent", [0, 1, 3, 6, 10])
@pytest.mark.parametrize("query", [
    And(P, AtLeast(2, "hasMother", P)),
    # the other restriction of the same element is written first
    And(P, And(Exists("hasParent", P), AtLeast(2, "hasMother", P))),
    And(And(Exists("hasParent", P), Exists("hasFriend", P)), AtLeast(3, "hasMother", P)),
])
def test_a_contradiction_between_two_counts_is_found_at_the_element_itself(
        query, independent, monkeypatch):
    # Functional(hasMother) is ⊤ ⊑ ≤1 hasMother.⊤, so no element has two of them,
    # whatever the other axioms say. The budget is what makes this a statement about the
    # order of the search: the independent axioms have 2^independent combinations per
    # element, and none of them may be tried.
    monkeypatch.setattr(tableau, "MAX_STEPS", 300)
    assert dl.concept_satisfiable(query, _people(independent)) is False


@pytest.mark.parametrize("independent", [0, 1, 3])
def test_a_contradiction_one_step_away_is_found_too(independent):
    # The friend, not the element asked about, would need two mothers.
    query = Exists("hasFriend", And(P, AtLeast(2, "hasMother", P)))
    assert dl.concept_satisfiable(query, _people(independent)) is False


@pytest.mark.parametrize("independent", [0, 3, 6])
def test_the_same_query_without_the_contradiction_is_satisfiable(independent):
    # One mother, and friends as many as asked for: hasParent and hasFriend are not
    # functional, and a person who is its own parent, mother and friend satisfies the
    # axioms, with X_i for every i.
    query = And(P, And(AtLeast(1, "hasMother", P), AtLeast(2, "hasFriend", P)))
    assert dl.concept_satisfiable(query, _people(independent)) is True


# --------------------------------------------------------------------------- #
# "At most n" is violated by n+1 elements that are KNOWN to differ.
# --------------------------------------------------------------------------- #

def _successors(count, concept):
    abox = ABox().assert_concept("a", concept)
    for i in range(count):
        abox.assert_role("a", f"b{i}", "r")
    return abox


@pytest.mark.parametrize("count, bound", [(28, 14), (40, 20), (60, 30), (30, 1)])
def test_named_successors_nobody_calls_distinct_never_exceed_a_bound(count, bound, monkeypatch):
    # There is no unique name assumption: all the names may denote one element.
    monkeypatch.setattr(tableau, "MAX_STEPS", 500)
    assert dl.abox_consistent(_successors(count, AtMost(bound, "r", Top()))) is True


@pytest.mark.parametrize("bound, consistent", [(2, False), (3, True), (4, True)])
def test_the_count_that_matters_is_the_largest_set_of_distinct_successors(bound, consistent):
    # 24 successors in 3 groups of 8, two of them asserted distinct exactly when they are
    # in different groups. A pairwise distinct set takes at most one from each group, so
    # the largest has 3 members: ≤2 is violated, and ≤3 is met by merging each group.
    abox = _successors(24, AtMost(bound, "r", Top()))
    for i, j in itertools.combinations(range(24), 2):
        if i % 3 != j % 3:
            abox.assert_distinct(f"b{i}", f"b{j}")
    assert dl.abox_consistent(abox) is consistent


@pytest.mark.parametrize("seed", range(6))
def test_the_search_for_a_distinct_set_agrees_with_trying_every_subset(seed):
    # The definition itself is the oracle: some k of the nodes, every two of them marked.
    rng = random.Random(seed)
    nodes = [f"n{i}" for i in range(8)]
    branch = tableau._Branch()
    for node in nodes + ["outside"]:
        branch.add_node(node)
    marked = {pair for pair in itertools.combinations(nodes, 2) if rng.random() < 0.3 + 0.1 * seed}
    for a, b in marked:
        branch.mark_distinct(a, b)
    branch.mark_distinct("outside", "n0")
    for k in range(10):
        by_definition = any(all(pair in marked for pair in itertools.combinations(subset, 2))
                            for subset in itertools.combinations(nodes, k))
        assert tableau._has_pairwise_distinct_subset(branch, nodes, k) is by_definition, k


# --------------------------------------------------------------------------- #
# The vocabulary of a TBox is every class it mentions, whichever axiom does.
# --------------------------------------------------------------------------- #

MOTHER, PARENT, CHILD = Atomic("Mother"), Atomic("Parent"), Atomic("Child")


@pytest.mark.parametrize("spelled", [
    lambda t: t.add_role_domain("hasChild", PARENT),
    lambda t: t.add(Exists("hasChild", Top()), PARENT),
])
def test_a_domain_axiom_and_the_inclusion_it_is_give_one_hierarchy(spelled):
    # Mother ⊑ ∃hasChild.⊤ and ∃hasChild.⊤ ⊑ Parent, so Mother ⊑ Parent; an element with
    # a child that is no Mother separates the two.
    tbox = spelled(TBox().add(MOTHER, Exists("hasChild", Top())))
    assert dl.classify(tbox).parents == {"Mother": frozenset({"Parent"}), "Parent": frozenset()}


@pytest.mark.parametrize("spelled", [
    lambda t: t.add_role_range("hasChild", And(CHILD, Atomic("Young"))),
    lambda t: t.add(Top(), ForAll("hasChild", And(CHILD, Atomic("Young")))),
])
def test_a_range_axiom_and_the_inclusion_it_is_give_one_hierarchy(spelled):
    # Only the range axiom names Child and Young. Mother is on none of the two and none
    # of them is under another: an element without edges can be in any combination.
    tbox = spelled(TBox().add(MOTHER, Exists("hasChild", Top())))
    nobody = frozenset()
    assert dl.classify(tbox).parents == {"Child": nobody, "Mother": nobody, "Young": nobody}


def test_a_contradictory_range_makes_the_class_that_needs_the_edge_empty():
    # Every child is a Rock and no Rock is anything (Rock ⊑ ⊥), so nobody has a child and
    # Mother is empty as well; two empty classes are equivalent. Rock is named by the
    # range axiom and by the inclusion, Empty only by the range axiom's filler.
    tbox = (TBox().add(MOTHER, Exists("hasChild", Top())).add(Atomic("Rock"), Bottom())
            .add_role_range("hasChild", And(Atomic("Rock"), Atomic("Empty"))))
    result = dl.classify(tbox)
    assert result.equivalents == {"Empty": frozenset({"Empty"}),
                                  "Mother": frozenset({"Mother", "Rock"})}
    assert result.parents["Mother"] == frozenset({"Empty"})
