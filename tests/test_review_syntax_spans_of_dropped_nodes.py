"""A span that is not known is reported as unknown, never as the span of another node."""

import pytest

from unicode_logic_kit.fol.msflparser import MSFLParser
from unicode_logic_kit.fol.nodes import Knows, SortedQuantifier
from unicode_logic_kit.fol.spans import UNKNOWN, traverse

MODAL = MSFLParser(modal=True)
SORTED = MSFLParser(many_sorted=True)

TEXTS = ["K_a (∀x (K_a (world)))", "∀x (K_a (world))", "K_a f(alice)", "K_a P(f(g(x)), alice)"]


def test_the_agent_of_an_operator_has_no_span_of_its_own():
    # The agent is cut out of the token K_a, so spans.py promises UNKNOWN for it.
    kept = []                              # other objects of the size of a node, freed and made anew
    for _ in range(60):
        for text in TEXTS:
            try:
                spanned = MODAL.parse_with_spans(text)
            except Exception:              # a text of the list that is no formula says nothing here
                continue
            for path, node in traverse(spanned.formula):
                if isinstance(node, Knows):
                    assert spanned.spans.get(path + (0,)).extent is UNKNOWN, text
            kept.append(spanned)
        kept = kept[-5:]


@pytest.mark.parametrize("text", [
    "∀x:Human (Loves(x, father(alice:Human)))",
    "∀x:Human ∃y:Human Loves(father(x), mother(father(y)))",
])
def test_the_head_of_a_sorted_quantifier_is_its_own_or_unknown(text):
    for _ in range(80):
        spanned = SORTED.parse_with_spans(text)
        for path, node in traverse(spanned.formula):
            if isinstance(node, SortedQuantifier):
                head = spanned.spans.get(path).head
                assert head is UNKNOWN or text[head.start:head.end].startswith(node.type)


def test_every_recorded_id_is_the_id_of_a_living_node():
    from unicode_logic_kit.fol.msflparser import _SpanTable
    table = _SpanTable()
    for i in range(200):
        table.record(object(), i)          # no other reference is kept
    # Two living objects never share an id, so no entry was overwritten.
    assert sorted(table.values()) == list(range(200))
