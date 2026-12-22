"""The background axioms of the first-order modal routes.

Every frame condition reaches the relation it is asked for, the alethic one or the one of an
agent; every term of the formula denotes an object; and every minted name reads back.
"""

import re

import pytest

from unicode_logic_kit import MSFLParser, is_valid
from unicode_logic_kit.api import parse_any
from unicode_logic_kit.fol.frames import (
    FRAME_CONDITIONS, FRAMES, UnsupportedFrameCondition, geach_axiom, modal_axiom, parse_geach,
    unguarded_frame_axiom,
)
from unicode_logic_kit.fol.modal_translation import frame_axioms
from unicode_logic_kit.fol.nodes import (
    Atom, Believes, Box, Constant, Diamond, Function, Implies, Knows, Measure, Not,
    PredicateTerm, Quantifier, Variable,
)
from unicode_logic_kit.fol.qml import (
    qml_axioms, qml_is_valid, qml_validity_formula, to_thf_modal,
)

ANN = Constant("ann")
X = Variable("x")
P = Atom("P", [])


def for_ann(node):
    """The schema about □ and ◇ as one about what ann believes: B for □, ¬B¬ for ◇."""
    node = node.map_children(for_ann)
    if isinstance(node, Box):
        return Believes(ANN, node.formula)
    if isinstance(node, Diamond):
        return Not(Believes(ANN, Not(node.formula)))
    return node


# ---------------------------------------------------------------------------
# Every condition reaches an agent's relation
# ---------------------------------------------------------------------------

#: The systems that consist of one condition, with the schema that condition corresponds to
#: (Blackburn, de Rijke, Venema, Modal Logic, section 3.6). The schema is valid in the system
#: and not in K.
ONE_CONDITION = [
    ("T", "T"), ("KD", "D"), ("K4", "4"), ("KB", "B"), ("K5", "5"),
    ("KCD", "CD"), ("KC4", "C4"), ("KShift", "Mshift"), ("Ver", "Ver"),
]


@pytest.mark.parametrize("system, axiom", ONE_CONDITION)
def test_the_system_of_an_agent_validates_its_axiom(system, axiom):
    schema = for_ann(modal_axiom(axiom))
    assert qml_is_valid(schema, systems={"doxastic": system}) is True
    assert qml_is_valid(schema, systems={"doxastic": "K"}, timeout=3000) is False


@pytest.mark.parametrize("spec", ["G(1,1,1,1)", "G(0,2,1,0)", "G(0,1,3,0)"])
def test_a_scott_lemmon_system_is_accepted_for_an_agent_too(spec):
    """G(1,1,1,1) is ◇□p → □◇p, G(0,2,1,0) is □□p → □p, G(0,1,3,0) is □p → □□□p."""
    schema = for_ann(geach_axiom(parse_geach(spec)))
    assert qml_is_valid(schema, systems={"doxastic": spec}) is True
    assert qml_is_valid(schema, timeout=3000) is False


@pytest.mark.parametrize("frame", list(FRAMES) + ["G(1,1,1,1)", "G(2,1,0,3)"])
def test_the_two_places_of_a_system_agree(frame):
    """What frame= refuses, systems= refuses; what it takes gives one axiom per condition,
    besides the typing of the relation."""
    formula = Knows(ANN, P)
    try:
        qml_axioms("constant", frame, formula=Box(P))
    except UnsupportedFrameCondition:
        with pytest.raises(UnsupportedFrameCondition, match="epistemic"):
            qml_axioms("constant", "K", {"epistemic": frame}, formula=formula)
        return
    axioms = [a for a in qml_axioms("constant", "K", {"epistemic": frame}, formula=formula)
              if "Rk(" in a.to_unicode_str()]
    assert len(axioms) == 1 + len(FRAMES.get(frame, (frame,)))


@pytest.mark.parametrize("system", ["GL", "S4.1", "Grz"])
def test_a_system_beyond_first_order_logic_is_refused_whatever_the_formula_mentions(system):
    with pytest.raises(UnsupportedFrameCondition, match="cannot express"):
        qml_is_valid(Implies(P, P), systems={"epistemic": system})


def test_a_condition_without_a_builder_cannot_be_dropped(monkeypatch):
    """A condition that enters the registry alone is refused, not left out."""
    monkeypatch.setitem(FRAMES, "New", ("brand_new",))
    monkeypatch.setitem(FRAME_CONDITIONS, "brand_new", FRAME_CONDITIONS["refl"])
    for options in ({"frame": "New"}, {"systems": {"epistemic": "New"}}):
        with pytest.raises(UnsupportedFrameCondition, match="brand_new"):
            qml_axioms(**options)
    with pytest.raises(UnsupportedFrameCondition, match="brand_new"):
        to_thf_modal(Box(P), frame="New")


def test_the_thf_export_writes_a_scott_lemmon_frame():
    """G(1,1,1,1): r W U and r W V have a common successor T. G(0,1,2,0) is transitivity:
    W = U, a path W-Z0-V, and U sees a T that is V."""
    assert ("thf(geach_1_1_1_1, axiom, ( ! [W: mu, U: mu, V: mu] : ( ( ( r @ W @ U ) & "
            "( r @ W @ V ) ) => ? [T: mu] : ( ( r @ U @ T ) & ( r @ V @ T ) ) ) ))."
            ) in to_thf_modal(Box(P), frame="G(1,1,1,1)")
    assert ("( ( ( W = U ) & ( ? [Z0: mu] : ( ( r @ W @ Z0 ) & ( r @ Z0 @ V ) ) ) ) => "
            "? [T: mu] : ( ( r @ U @ T ) & ( V = T ) ) )"
            ) in to_thf_modal(Box(P), frame="G(0,1,2,0)")
    with pytest.raises(ValueError, match="to_thf_modal: unknown frame 'K9'"):
        to_thf_modal(Box(P), frame="K9")


# ---------------------------------------------------------------------------
# Every term is an object
# ---------------------------------------------------------------------------

#: Terms that denote one individual, none of them a plain constant.
TERMS = [
    Measure(ANN, Constant("height")),
    Function("f", [Measure(ANN, Constant("height"))]),
    Measure(Function("f", [ANN]), Constant("height")),
    Function("f", ()),
    Function("g", [Function("f", ())]),
]


@pytest.mark.parametrize("term", TERMS, ids=lambda t: t.to_unicode_str())
@pytest.mark.parametrize("mode", ["constant", "possibilist"])
def test_a_term_denotes_an_object(term, mode):
    """Instantiation, generalisation and existence at a term, classical laws without a modal
    operator: in a constant domain the classical verdict applies at every world."""
    every, some = Quantifier("∀", X, Atom("P", [X])), Quantifier("∃", X, Atom("P", [X]))
    here = Atom("P", [term])
    for law in (Implies(every, here), Implies(here, some),
                Quantifier("∃", X, Atom("=", [X, term]))):
        assert is_valid(law)
        assert qml_is_valid(law, mode=mode) is True
    assert qml_is_valid(Implies(some, here), mode=mode, timeout=3000) is False


def test_an_argument_that_is_no_individual_is_refused_by_name():
    with pytest.raises(NotImplementedError, match="PredicateTerm 'Q'"):
        qml_is_valid(Atom("P", [PredicateTerm("Q")]))
    count = MSFLParser(modal=True).parse("□(|{x : P(x)}| > 2)")
    with pytest.raises(NotImplementedError, match="Cardinality"):
        qml_is_valid(count)


# ---------------------------------------------------------------------------
# Minted names read back
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("spec", ["G(2,1,1,1)", "G(3,2,2,3)", "G(0,3,2,0)"])
@pytest.mark.parametrize("prefix", ["v", "w", "z"])
def test_a_scott_lemmon_axiom_reads_back(spec, prefix):
    """A path of k steps passes k - 1 worlds of its own: with the four of the condition the
    axiom binds 4 + Σ max(k - 1, 0) variables, all of them different."""
    axiom = unguarded_frame_axiom(f"geach:{spec[2:-1]}", prefix=prefix)
    result = parse_any(axiom.to_unicode_str())
    assert result.ok and result.formula == axiom
    bound = [n.variable.name for n in axiom.walk() if isinstance(n, Quantifier)]
    assert len(bound) == len(set(bound)) == 4 + sum(max(k - 1, 0) for k in parse_geach(spec))


@pytest.mark.parametrize("formula", [
    Box(Atom("P", [Function("f", [ANN])])),
    Box(Atom("P", [Function("f", [ANN, Function("g", [ANN])])])),
    Knows(Function("mother", [ANN]), P),
])
def test_the_whole_validity_query_reads_back(formula):
    query = qml_validity_formula(formula, frame="G(2,1,1,1)", systems={"epistemic": "KCD"})
    result = parse_any(query.to_unicode_str())
    assert result.ok and result.formula == query
    assert not re.search(r"_\w", query.to_unicode_str())
    assert all(parse_any(a.to_unicode_str()).ok
               for a in frame_axioms(Box(P), "G(2,1,1,1)"))
