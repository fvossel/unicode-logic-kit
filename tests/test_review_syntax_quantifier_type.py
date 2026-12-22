"""A quantifier has one type, whichever of its two spellings built it.

``Quantifier("forall", …)`` is documented next to ``Quantifier("∀", …)``. The node stores the glyph,
so the two are one formula on every route, and a word that is no quantifier is refused where the
node is built instead of being read as an existential further on.
"""

import pytest

from unicode_logic_kit.api import prove
from unicode_logic_kit.fol.nodes import (
    Atom, Implies, Node, Quantifier, SecondOrderQuantifier, SortedQuantifier, Variable,
)
from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.hol.ho_modal import to_isabelle_ho_modal, to_thf_ho_modal
from unicode_logic_kit.hol.thirdorder import to_isabelle_to, to_thf_to

X = Variable("x")
PX = Atom("P", (X,))

_BUILDERS = [
    lambda kind: Quantifier(kind, X, PX),
    lambda kind: SortedQuantifier(kind, X, "S", PX),
    lambda kind: SecondOrderQuantifier(kind, "P", 1, PX),
]


@pytest.mark.parametrize("build", _BUILDERS)
@pytest.mark.parametrize("word, glyph", [("forall", "∀"), ("exists", "∃")])
def test_the_word_and_the_glyph_build_one_node(build, word, glyph):
    node = build(word)
    assert node.type == glyph
    assert node == build(glyph)
    assert hash(node) == hash(build(glyph))
    assert node.to_unicode_str() == build(glyph).to_unicode_str()
    assert node.to_dict()["type"] == glyph
    # a dict written by an older version holds the word; it loads as the same node
    assert Node.from_dict({**node.to_dict(), "type": word}) == node


@pytest.mark.parametrize("build", _BUILDERS)
@pytest.mark.parametrize("kind", ["some", "", "FORALL", None, 1])
def test_a_type_that_is_no_quantifier_is_refused_when_the_node_is_built(build, kind):
    with pytest.raises(ValueError, match="unknown quantifier type"):
        build(kind)


@pytest.mark.parametrize("export", [to_thf_to, to_isabelle_to, to_thf_ho_modal, to_isabelle_ho_modal])
def test_the_exporters_write_the_word_spelling_like_the_glyph(export):
    # ∃x P(x) → ∀x P(x) is not valid (domain {0, 1}, P = {0}), so the text must not hold two
    # existentials: it has to be the text of the formula built with the glyph.
    by_word = Implies(Quantifier("exists", X, PX), Quantifier("forall", X, PX))
    by_glyph = Implies(Quantifier("∃", X, PX), Quantifier("∀", X, PX))
    both_existential = Implies(Quantifier("∃", X, PX), Quantifier("∃", X, PX))
    assert export(by_word) == export(by_glyph)
    assert export(by_word) != export(both_existential)


def test_the_sorted_word_spelling_is_decided():
    # ∀x:S P(x) ⊢ ∃x:S P(x): a sort is never empty, so some element of S has P.
    assert prove(SortedQuantifier("exists", X, "S", PX),
                 [SortedQuantifier("forall", X, "S", PX)]).status == "proved"
    # ∃x:S P(x) ⊬ ∀x:S P(x): S = {0, 1}, P = {0}.
    assert prove(SortedQuantifier("forall", X, "S", PX),
                 [SortedQuantifier("exists", X, "S", PX)]).status == "refuted"


def test_the_text_of_the_word_spelling_reads_back():
    node = Quantifier("forall", X, PX)
    assert MSFLParser().parse(node.to_unicode_str()) == node
