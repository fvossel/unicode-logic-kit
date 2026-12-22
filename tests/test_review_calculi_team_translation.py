"""The translation of a dependence sentence adds no identity to it, so no reading of ``=`` can change it.

A Skolem function is stated as a total relation whose every value will do. Any function inside such a
relation is a Skolem function, and the graph of one is such a relation.
"""

import itertools

import pytest

from unicode_logic_kit import MSFLParser, Structure, api, dependence_to_eso, team_models
from unicode_logic_kit.fol.nodes import Atom, SecondOrderQuantifier
from unicode_logic_kit.hol.secondorder import to_isabelle_so, to_thf_so
from unicode_logic_kit.semantics.secondorder import holds

parse = MSFLParser(dependence=True).parse


def _without_identity(node):
    """The formula with an ordinary relation Feq in the place of ``=``, which is what the exporters write."""
    node = node.map_children(_without_identity)
    return Atom("Feq", node.args) if isinstance(node, Atom) and node.predicate == "=" else node


NO_EQUALITY = ["∀x ∃y (P(y) ∨ ¬P(y))", "∃y P(y)", "∀x ∃y =(x, y)", "∀x ∃y (=(y) ∧ R(x, y))", "∀x ∃y/{x} R(x, y)",
               "∀x ∃y (=(x, y) ∧ R(x, y) ∧ ¬R(y, x))"]


@pytest.mark.parametrize("text", NO_EQUALITY)
def test_the_translation_writes_no_equality_the_sentence_does_not_have(text):
    eso = dependence_to_eso(parse(text))
    assert isinstance(eso, SecondOrderQuantifier)
    assert not any(isinstance(n, Atom) and n.predicate == "=" for n in eso.walk())
    assert "feq" not in to_isabelle_so(eso) and "feq" not in to_thf_so(eso)


@pytest.mark.parametrize("text", NO_EQUALITY + [
    "∀x ∃z (z = x ∧ ∃y/{x} (y = x))",
    # the sentence binds the names the axioms use as well
    "∀x0 ∃y0 R(x0, y0)", "∀y0 ∀x1 ∃x0 (=(y0, x0) ∧ R(x0, x1))", "∀x ∃y ∃z (R(x, y) ∧ R(y, z))",
])
def test_the_printed_translation_reads_back_as_the_formula(text):
    eso = dependence_to_eso(parse(text))
    read = api.parse_any(eso.to_unicode_str())
    assert read.ok and read.formula == eso, read.errors


def test_a_sentence_that_uses_the_names_of_the_axioms_keeps_its_meaning():
    # ∀x0 ∃y0 R(x0, y0) and ∀x ∃y R(x, y) are one statement: every element has a successor
    for relation in ({(0, 1), (1, 0)}, {(0, 1)}, {(0, 0), (1, 0)}, set()):
        structure = Structure([0, 1], predicates={("R", 2): relation})
        expected = {a for a, _b in relation} == {0, 1}
        for text in ("∀x0 ∃y0 R(x0, y0)", "∀x ∃y R(x, y)"):
            assert holds(dependence_to_eso(parse(text)), structure) is expected


@pytest.mark.parametrize("text, valid", [
    # y := any element makes P(y) ∨ ¬P(y) true, and y := x is a function of x
    ("∀x ∃y (P(y) ∨ ¬P(y))", True),
    ("∀x ∃y =(x, y)", True),
    # nothing is a P when P is empty
    ("∃y P(y)", False),
])
def test_what_is_exported_is_true_where_the_sentence_is(text, valid):
    sentence = parse(text)
    exported = _without_identity(dependence_to_eso(sentence))
    truths = []
    for size in (1, 2):
        for extension in itertools.chain.from_iterable(
                itertools.combinations(range(size), k) for k in range(size + 1)):
            structure = Structure(range(size), predicates={("P", 1): {(d,) for d in extension},
                                                           ("Feq", 2): set()})
            truths.append(holds(exported, structure))
            assert truths[-1] == team_models(structure, sentence)
    assert all(truths) == valid


def test_a_dependence_is_kept_by_a_relation_with_several_values():
    # ∀x ∃y (=(y) ∧ R(x, y)): one y for every x. On {0, 1} with R = {(0,0), (1,1)} each x has a y, but no
    # y serves both. A total F ⊆ {0, 1} with both values asks R(0,1) as well, so it does not cheat.
    diagonal = Structure([0, 1], predicates={("R", 2): {(0, 0), (1, 1)}})
    sink = Structure([0, 1], predicates={("R", 2): {(0, 1), (1, 1)}})
    constant, free = parse("∀x ∃y (=(y) ∧ R(x, y))"), parse("∀x ∃y R(x, y)")
    assert holds(dependence_to_eso(constant), diagonal) is False
    assert holds(dependence_to_eso(constant), sink) is True
    assert holds(dependence_to_eso(free), diagonal) is True
    slashed = parse("∀x ∃y/{x} R(x, y)")
    assert holds(dependence_to_eso(slashed), diagonal) is False
    assert holds(dependence_to_eso(slashed), sink) is True


def test_signalling_through_an_equality_the_sentence_writes():
    # ∀x ∃z (z = x ∧ ∃y/{x} y = x): y reads x off z, so it is true everywhere; without z it is not
    two = Structure([0, 1])
    assert holds(dependence_to_eso(parse("∀x ∃z (z = x ∧ ∃y/{x} (y = x))")), two) is True
    assert holds(dependence_to_eso(parse("∀x ∃y/{x} (y = x)")), two) is False
