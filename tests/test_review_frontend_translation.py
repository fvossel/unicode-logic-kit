"""What a translation owes next to the image: every guard's fact, for every term that crosses.

A guarded image answers a question only together with the facts its guards ask about: that the
anchor world is a world, that a constant is an object, that a sort is non-empty, that a relation
has the frame condition of its system. An edge owes them for each term that crosses it, the
premises a Sentence carries included, so an entailment that holds before the conversion holds
after it.

Every verdict below is derived by hand; the reason stands next to it.
"""

import pytest

from unicode_logic_kit import MSFLParser, api
from unicode_logic_kit.comorphism import Comorphism, ComorphismRegistry, DEFAULT_REGISTRY
from unicode_logic_kit.fol.qml import qml_is_valid
from unicode_logic_kit.logic import FOL, MODAL, MSFOL, QML, Sentence

FOL_ = MSFLParser()
MODAL_ = MSFLParser(modal=True)
SORTED = MSFLParser(many_sorted=True)
SORTED_MODAL = MSFLParser(many_sorted=True, modal=True)


def texts(terms):
    return [term.to_unicode_str() for term in terms]


# ---------------------------------------------------------------------------
# The quantified modal edge: the image and its axioms give the validity verdict
# ---------------------------------------------------------------------------

QML_VALID = [
    ("□P → P", {"frame": "T"}, "the anchor world sees itself"),
    ("Ⓖ(P) → P", {}, "henceforth includes now"),
    ("P → ◇P", {"frame": "S4"}, "the anchor world is a world that it sees"),
    ("∀x P(x) → P(alice)", {}, "alice is one of the objects"),
    ("∀x P(x) → P(father(alice))", {}, "a function maps objects to objects"),
    ("∀x P(x) → P(y)", {}, "y is an unknown object"),
    ("∀x P(x) → P(y)", {"mode": "varying"}, "y exists at the world of evaluation"),
    ("∀x P(x) → ∃x P(x)", {"mode": "varying"}, "something exists at every world"),
    ("K_alice P → P", {"systems": {"epistemic": "S5"}}, "alice's knowledge is factive"),
]

QML_INVALID = [
    ("□P → P", {}, "in K the anchor world need not see itself"),
    ("P(alice) → ∀x P(x)", {}, "another object may lack P"),
    ("∀x P(x) → P(alice)", {"mode": "varying"}, "alice need not exist at the world"),
    ("K_alice P → P", {}, "nothing makes alice's knowledge factive"),
]


@pytest.mark.parametrize("text,options,why", QML_VALID)
def test_a_valid_quantified_modal_formula_is_proved_through_its_image(text, options, why):
    formula = MODAL_.parse(text)
    assert api.prove(FOL(QML(formula), **options)).status == "proved", why
    assert qml_is_valid(formula, **options) is True, why


@pytest.mark.parametrize("text,options,why", QML_INVALID)
def test_an_invalid_one_is_not(text, options, why):
    image = FOL(QML(MODAL_.parse(text)), **options)
    assert api.prove(image, timeout=2000).status != "proved", why


def test_the_type_of_every_free_term_is_among_the_axioms():
    image = FOL(QML(MODAL_.parse("P(alice) ∨ Q(y)")))
    assert image.term.to_unicode_str() == "P(alice, w) ∨ Q(y, w)"
    # the three free terms of the image are the world w, the object alice and the object y
    assert {"World(w)", "Object(alice)", "Object(y)"} <= set(texts(image.axioms))


def test_a_sorted_constant_is_typed_and_is_in_its_sort():
    f = SORTED_MODAL.parse("∀x:Human P(x) → P(alice:Human)")
    # alice is a Human by the annotation, so the universal premise applies to her
    assert api.prove(FOL(QML(f))).status == "proved"


# ---------------------------------------------------------------------------
# The premises a Sentence carries owe side conditions of their own
# ---------------------------------------------------------------------------

CARRIED = [
    # (logic, parser of the premise, goal, premise, options, does it follow, why);
    # the goals of the sorted cases are unsorted, so the classical parser reads them
    ("msfol", SORTED, "∃x Q(x)", "∀x:Human Q(x)", {}, True, "Human is not empty"),
    ("msfol", SORTED, "∃x (Human(x) ∧ Q(x))", "Q(socrates:Human)", {}, True,
     "socrates is a Human"),
    ("msfol", SORTED, "∀x Q(x)", "∀x:Human Q(x)", {}, False, "a non-Human may lack Q"),
    ("modal", MODAL_, "P", "□P", {"frame": "T"}, True, "the world sees itself"),
    ("modal", MODAL_, "P", "□P", {}, False, "in K it need not"),
    ("modal", MODAL_, "Ⓝ(P)", "Ⓖ(P)", {}, True, "the next step is one of the later steps"),
    ("modal", MODAL_, "Ⓖ(P)", "Ⓝ(P)", {}, False, "one step says nothing about all"),
    ("modal", MODAL_, "P", "K_alice P", {"systems": {"epistemic": "T"}}, True,
     "knowledge is factive in T"),
    ("qml", MODAL_, "P", "□P", {"frame": "T"}, True, "the world sees itself"),
    ("qml", MODAL_, "Ⓝ(P)", "Ⓖ(P)", {}, True, "the next step is one of the later steps"),
    ("qml", MODAL_, "∃x A(x)", "∃w A(w)", {}, True,
     "a renamed bound variable: both images must speak about one anchor world"),
    ("qml", MODAL_, "P(alice)", "∀w P(w)", {}, True, "alice is one of the objects"),
]


@pytest.mark.parametrize("logic,parser,goal,premise,options,follows,why", CARRIED)
def test_a_carried_premise_brings_its_side_conditions(
        logic, parser, goal, premise, options, follows, why):
    reader = FOL_ if logic == "msfol" else parser
    sentence = Sentence(reader.parse(goal), logic, axioms=(parser.parse(premise),))
    status = api.prove(FOL(sentence, **options), timeout=3000).status
    assert (status == "proved") is follows, why


def test_the_carried_premise_comes_first_and_every_condition_once():
    s = Sentence(SORTED.parse("∃x:Human Q(x)"), "msfol",
                 axioms=(SORTED.parse("∀x:Human Q(x)"), SORTED.parse("Q(socrates:Human)")))
    image = FOL(s)
    assert image.term.to_unicode_str() == "∃x (Human(x) ∧ Q(x))"
    # both premises, then: Human is non-empty (asked for three times, owed once), and
    # socrates is a Human
    assert texts(image.axioms) == ["∀x (Human(x) → Q(x))", "Q(socrates)",
                                   "∃x0 Human(x0)", "Human(socrates)"]


def test_an_axiom_of_an_earlier_edge_brings_its_side_conditions_too():
    # x -> msfol -> fol, where the first edge owes a sorted sentence: its sort is non-empty,
    # which only the second edge can say
    registry = ComorphismRegistry()
    registry.register(Comorphism(
        name="first", source="x", target="msfol", apply=lambda t: t, guarantee="faithful",
        axioms=lambda t: (SORTED.parse("∀x:Human Q(x)"),)))
    registry.register(next(e for e in DEFAULT_REGISTRY.edges() if e.name == "to_fol"))
    result = registry.translate(FOL_.parse("∃x Q(x)"), "x", "fol")
    assert texts(result.axioms) == ["∀x (Human(x) → Q(x))", "∃x0 Human(x0)"]
    assert result.guarantee == "faithful"
    assert api.prove(result.result, list(result.axioms)).status == "proved"


def test_a_premise_that_cannot_cross_is_refused_and_not_dropped():
    # the propositional translation has no reading of an identity
    s = Sentence(MODAL_.parse("P"), "modal", axioms=(MODAL_.parse("alice = bob"),))
    with pytest.raises(ValueError, match="cannot carry an axiom"):
        FOL(s)
    # the term's own refusal stays the refusal of the term
    with pytest.raises(NotImplementedError):
        FOL(Sentence(MODAL_.parse("alice = bob"), "modal", axioms=(MODAL_.parse("P"),)))


# ---------------------------------------------------------------------------
# An option that nothing reads is refused, also when there is nothing to convert
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("options", [{"frame": "T"}, {"signature": None}, {"speed": 1}])
def test_a_sentence_already_in_the_logic_takes_no_option(options):
    image = FOL(MODAL(MODAL_.parse("□P → P")))          # built for K, where it is not valid
    with pytest.raises(ValueError, match="accepted by no edge"):
        FOL(image, **options)
    assert FOL(image) is image


def test_a_wrapped_term_converted_to_its_own_logic_takes_no_option_either():
    s = MSFOL(SORTED.parse("∀x:Human Q(x)"))
    with pytest.raises(ValueError, match="accepted by no edge"):
        MSFOL(s, signature=None)
