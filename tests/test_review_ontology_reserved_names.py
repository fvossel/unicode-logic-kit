"""Names that are not free to be used, and the white space around a literal.

A name OWL 2 gives a meaning, and a symbol the kit's own images use, is read with that
meaning or refused by name; it is never the name of something else. Every verdict below
is derived by hand in a comment.
"""

import pytest

import unicode_logic_kit.dl as dl
from unicode_logic_kit import api
from unicode_logic_kit.dl import (
    ABox, And, Atomic, AtLeast, Bottom, DataExists, DataHasValue, Datatype, DatatypeRestriction,
    Exists, ForAll, HasValue, Literal, Not, RoleExpressionError, TBox, Top, UnsupportedConceptError,
    UnsupportedDatatypeError,
)
from unicode_logic_kit.dl.owl_functional import (
    OwlFunctionalUnsupportedError, parse_owl_functional, parse_owl_functional_axioms,
)
from unicode_logic_kit.dl.owl_manchester import ManchesterSyntaxError, parse_manchester_role_axiom
from unicode_logic_kit.fol.nodes import Constant, Not as Negation, Number

A, B = Atomic("A"), Atomic("B")
COMPARISONS = ["=", "≠", "<", ">", "≤", "≥"]
AT_MOST_FIVE = DatatypeRestriction(
    Datatype("xsd:integer"), (("xsd:maxInclusive", Literal("5", "xsd:integer")),))


# --------------------------------------------------------------------------- #
# owl:Thing is ⊤ and owl:Nothing is ⊥, in every spelling and every syntax.
# --------------------------------------------------------------------------- #

OWL = "http://www.w3.org/2002/07/owl#"
THING, NOTHING = ["owl:Thing", f"{OWL}Thing"], ["owl:Nothing", f"{OWL}Nothing"]


@pytest.mark.parametrize("name, concept", [(n, Top()) for n in THING] + [(n, Bottom()) for n in NOTHING])
def test_every_reader_reads_the_two_built_in_classes_as_what_they_are(name, concept):
    bracketed = f"<{name}>" if name.startswith("http") else name
    if ":" == name[3]:                              # the glyph syntax has no full IRIs
        assert dl.parse_concept(f"∃r.{name}") == Exists("r", concept)
    assert dl.parse_manchester(f"r some {bracketed}") == Exists("r", concept)
    assert dl.parse_owl_functional_class_expression(f"ObjectSomeValuesFrom(r {bracketed})") == \
        Exists("r", concept)


def test_the_verdicts_of_the_glyph_syntax_are_those_of_the_empty_and_the_universal_class():
    # Nothing is an owl:Nothing, so nobody has one as an r-successor; and everything is
    # an owl:Thing, so every class is under it and no satisfiable class is disjoint from it.
    assert dl.concept_satisfiable(dl.parse_concept("∃r.owl:Nothing")) is False
    assert dl.concept_satisfiable(dl.parse_concept("∀r.owl:Nothing")) is True
    assert dl.concept_satisfiable(dl.parse_concept("¬owl:Thing")) is False
    assert dl.subsumes(*dl.parse_gci("Dog ⊑ owl:Thing")) is True
    assert dl.subsumes(*dl.parse_gci("owl:Thing ⊑ Dog")) is False


def _routes(concept):
    """Everything that reads a class name out of a concept somebody built by hand."""
    tbox, abox = TBox().add(A, concept), ABox().assert_concept("a", concept)
    return {
        "tableau": lambda: dl.concept_satisfiable(concept),
        "tableau, TBox": lambda: dl.subsumes(A, B, tbox),
        "tableau, ABox": lambda: dl.abox_consistent(abox),
        "tableau, range": lambda: dl.concept_satisfiable(A, TBox().add_role_range("r", concept)),
        "classify": lambda: dl.classify(tbox),
        "first-order image": lambda: dl.concept_to_fol(concept),
        "image of a knowledge base": lambda: dl.kb_to_fol(tbox, abox),
        "modal image": lambda: dl.concept_to_modal(concept),
    }


@pytest.mark.parametrize("route", list(_routes(A)))
@pytest.mark.parametrize("name, remedy", [("owl:Thing", "dl.Top()"), (f"{OWL}Nothing", "dl.Bottom()")])
@pytest.mark.parametrize("build", [lambda c: c, lambda c: Exists("r", And(A, Not(c)))], ids=["itself", "inside"])
def test_a_hand_built_class_with_a_built_in_name_is_refused_by_name(route, name, remedy, build):
    with pytest.raises(UnsupportedConceptError) as refusal:
        _routes(build(Atomic(name)))[route]()
    assert repr(name) in str(refusal.value) and remedy in str(refusal.value)


@pytest.mark.parametrize("name", ["owl:Thing", f"{OWL}Nothing"])
def test_the_external_reasoner_routes_refuse_it_before_they_ask(name, monkeypatch):
    # No reasoner runs here: the refusal comes before the check that one is installed.
    from unicode_logic_kit.dl import owl_reasoner
    from unicode_logic_kit.hets import owl_backend

    def never(*_args, **_kwargs):
        raise AssertionError("the question was asked")
    monkeypatch.setattr(owl_reasoner, "_require_available", never)
    concept = Exists("r", Atomic(name))
    with pytest.raises(UnsupportedConceptError, match="BUILT-IN class"):
        dl.external_concept_satisfiable(concept)
    with pytest.raises(UnsupportedConceptError, match="BUILT-IN class"):
        dl.external_abox_consistent(ABox().assert_concept("a", concept))
    with pytest.raises(UnsupportedConceptError, match="BUILT-IN class"):
        owl_backend._render_document(TBox().add(A, concept), ABox())


# --------------------------------------------------------------------------- #
# A role called like a comparison atom of the image.
# --------------------------------------------------------------------------- #

def _document(role):
    return (f"Ontology(ObjectPropertyAssertion({role} a b) ClassAssertion(DataSomeValuesFrom("
            f'd DatatypeRestriction(xsd:integer xsd:maxInclusive "5"^^xsd:integer)) a))')


def test_an_ordering_facet_beside_a_role_with_an_ordinary_name_is_consistent():
    # Two elements a and b, le = {(a, b)} and one data value 5 with d(a, 5): 5 ≤ 5.
    tbox, abox = parse_owl_functional(_document("le"))
    kb = dl.kb_to_fol(tbox, abox)
    assert api.prove(Negation(kb.formula), kb.axioms, timeout=20000).status == "refuted"


@pytest.mark.parametrize("name", COMPARISONS)
def test_a_role_called_like_a_comparison_is_refused_by_every_builder(name):
    # Its atom over two terms would BE the comparison: with '≤' the axiom that types the
    # role would make both sides of the facet atom v ≤ 5 individuals, and no data value is one.
    kind = {"=": "EQUALITY", "≠": "DISEQUALITY"}.get(name, "ORDERING")
    for build in (lambda: TBox().add_role_inclusion(name, "r"), lambda: TBox().add_transitive_role(name),
                  lambda: TBox().add_role_domain(name, A), lambda: TBox().add_functional_data_property(name),
                  lambda: ABox().assert_role("a", "b", name),
                  lambda: ABox().assert_data("a", name, Literal("5", "xsd:integer"))):
        with pytest.raises(RoleExpressionError, match=f"{kind} atom"):
            build()
            # (a builder that does not look yet leaves it to the image)
            abox = ABox().assert_role("a", "b", name)
            dl.kb_to_fol(TBox(), abox)
    for concept in (Exists(name, A), AtLeast(2, name, A), HasValue(name, "a"), DataExists(name, AT_MOST_FIVE)):
        with pytest.raises(ValueError, match=f"{kind} atom"):
            dl.concept_to_fol(concept)


@pytest.mark.parametrize("spelled", ["≤", "≥", "≠", "<=>"])
@pytest.mark.parametrize("axiom", ["TransitiveObjectProperty({})", "SubObjectPropertyOf(r {})",
                                   "DataPropertyDomain({} A)"])
def test_the_document_readers_refuse_the_one_axiom(spelled, axiom):
    text = axiom.format(spelled)
    with pytest.raises(OwlFunctionalUnsupportedError, match="atom"):
        parse_owl_functional(f"Ontology({text})")
    document = parse_owl_functional_axioms(f"Ontology({text} SubClassOf(A B))")
    assert document.accepted == 1 and [r.text for r in document.refused] == [text]
    assert document.tbox.inclusions == [(A, B)]


@pytest.mark.parametrize("axiom", ["≤ Domain: A", "r SubPropertyOf: ≥", "≠ Characteristics: Transitive"])
def test_the_manchester_role_axiom_reader_refuses_it_too(axiom):
    with pytest.raises(ManchesterSyntaxError, match="atom"):
        parse_manchester_role_axiom(axiom)


# --------------------------------------------------------------------------- #
# An individual called like a literal of the same knowledge base.
# --------------------------------------------------------------------------- #

TEXT = Literal("x", "xsd:string")


def _facts(individual):
    return ABox().assert_data(individual, "d", TEXT)


def test_an_individual_is_never_the_data_value_of_that_text():
    # An individual with one d-value "x" is consistent, whatever it is called; as the
    # constant of the literal it would be a data value and an individual at once.
    kb = dl.kb_to_fol(TBox(), _facts("x"))
    assert api.prove(Negation(kb.formula), kb.axioms, timeout=20000).status == "refuted"
    clashing = TEXT.to_term().name
    assert clashing == '"x"^^xsd:string'
    with pytest.raises(UnsupportedDatatypeError, match="name of an individual"):
        dl.kb_to_fol(TBox(), _facts(clashing))
    # the two stand in different parts of the question
    with pytest.raises(UnsupportedDatatypeError, match="name of an individual"):
        dl.kb_to_fol(TBox().add(A, DataHasValue("d", TEXT)), ABox().assert_concept(clashing, A))
    with pytest.raises(UnsupportedDatatypeError, match="name of an individual"):
        kb = dl.kb_to_fol(TBox(), _facts("a"), query=[HasValue("r", clashing)])


def test_a_quoted_name_without_that_literal_is_an_ordinary_individual():
    clashing = TEXT.to_term().name
    kb = dl.kb_to_fol(TBox().add(A, B), ABox().assert_concept(clashing, A))
    assert api.prove(kb.instance_goal(clashing, B), kb.premises, timeout=20000).status == "proved"


# --------------------------------------------------------------------------- #
# A class called like a truth constant has no propositional letter.
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("name", ["⊤", "⊥", "$true", "$false"])
def test_a_class_called_like_a_truth_constant_is_refused_in_the_modal_image_only(name):
    # As a class it can have members and non-members, so it and its complement are
    # satisfiable; the proposition of that name is true everywhere or nowhere.
    concept = Atomic(name)
    assert dl.concept_satisfiable(concept) is True and dl.concept_satisfiable(Not(concept)) is True
    assert api.prove(dl.concept_to_fol(concept)).status == "refuted"
    assert api.prove(Negation(dl.concept_to_fol(concept))).status == "refuted"
    for nested in (concept, Not(concept), Exists("r", And(A, concept))):
        with pytest.raises(UnsupportedConceptError, match="truth constant"):
            dl.concept_to_modal(nested)


def test_the_constants_themselves_keep_their_modal_image():
    # ⊤ holds in every world; ∀r.⊥ holds in a world without successors only.
    for concept, status in ((Top(), "proved"), (Not(Bottom()), "proved"),
                            (ForAll("r", Bottom()), "refuted")):
        assert api.prove(dl.concept_to_modal(concept), timeout=20000).status == status


# --------------------------------------------------------------------------- #
# White space of a literal is XSD's: space, tab, line feed, carriage return.
# --------------------------------------------------------------------------- #

FOREIGN_SPACE = ["\u00a0", "\u000c", "\u000b", "\u2003", "\u3000", "\u0085", "\u2028", "\ufeff"]
COLLAPSING = [("xsd:integer", "5"), ("xsd:nonNegativeInteger", "5"), ("xsd:byte", "-5"),
              ("xsd:decimal", "1.5"), ("xsd:boolean", "true"), ("xsd:boolean", "0")]


@pytest.mark.parametrize("space", FOREIGN_SPACE, ids=lambda s: f"U+{ord(s):04X}")
@pytest.mark.parametrize("datatype, lexical", COLLAPSING)
def test_a_space_xsd_does_not_know_makes_the_literal_ill_typed(space, datatype, lexical):
    for text in (space + lexical, lexical + space, lexical + " " + space):
        with pytest.raises(UnsupportedDatatypeError, match="not a well-typed"):
            Literal(text, datatype)


@pytest.mark.parametrize("around", ["{}", " {}", "{}\t", "\n {} \r\n"])
@pytest.mark.parametrize("datatype, lexical, term", [
    ("xsd:integer", "5", Number(5)), ("xsd:decimal", "1.5", Number(1.5)),
    ("xsd:boolean", "true", Constant('"true"^^xsd:boolean')),
    ("xsd:boolean", "1", Constant('"true"^^xsd:boolean')),         # 1 is the value true
    ("xsd:dateTime", "2026-12-22T00:00:00Z", Constant('"2026-12-22T00:00:00Z"^^xsd:dateTime')),
    ("xsd:hexBinary", "0AFF", Constant('"0AFF"^^xsd:hexBinary')),
    ("xsd:anyURI", "http://x.org/", Constant('"http://x.org/"^^xsd:anyURI')),
])
def test_xsd_white_space_around_a_literal_is_no_part_of_its_value(around, datatype, lexical, term):
    assert Literal(around.format(lexical), datatype).to_term() == term


def test_white_space_in_a_string_belongs_to_the_value():
    # whiteSpace is preserve for xsd:string and replace for xsd:normalizedString, whose
    # values are strings: the constant is the one of the string ' x '
    assert Literal(" x\t", "xsd:string").to_term() == Constant('" x\t"^^xsd:string')
    assert Literal(" x\t", "xsd:normalizedString").to_term() == Constant('" x "^^xsd:string')


@pytest.mark.parametrize("digits, well_typed", [("9" * 6000, True), ("-" + "9" * 6000, False)])
def test_the_bounds_of_an_integer_type_are_checked_at_any_length(digits, well_typed):
    # xsd:nonNegativeInteger is ≥ 0 and has no upper bound; Python converts no text of
    # 6000 digits to an int, which is no property of the literal.
    if well_typed:
        assert Literal(digits, "xsd:nonNegativeInteger").lexical == digits
    else:
        with pytest.raises(UnsupportedDatatypeError, match="not a well-typed"):
            Literal(digits, "xsd:nonNegativeInteger")


# --------------------------------------------------------------------------- #
# The element a satisfiability question is asked about is nobody the question names.
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("concept, tbox, taken", [
    (Not(A), TBox(), {}),
    (And(Not(A), Not(dl.Nominal("_probe"))), TBox(), {"_probe"}),
    (Not(A), TBox().add(dl.Nominal("_probe"), A), {"_probe"}),
    (Not(A), TBox().add(dl.Nominal("_probe"), A).add(dl.Nominal("_probe1"), A), {"_probe", "_probe1"}),
    (Not(A), TBox().add_role_domain("r", HasValue("r", "_probe")), {"_probe"}),
    (Not(A), TBox().add_role_range("r", dl.Nominal("_probe")), {"_probe"}),
    (Not(A), TBox().add_data_property_domain("d", dl.Nominal("_probe")), {"_probe"}),
])
def test_both_external_routes_ask_about_an_individual_the_question_does_not_name(
        concept, tbox, taken, monkeypatch):
    # {_probe} ⊑ A and the question "is ¬A satisfiable?": yes, by an element that is not
    # the individual. Asked about _probe itself the answer would be no.
    from unicode_logic_kit.dl import owl_reasoner
    from unicode_logic_kit.hets import owl_backend
    asked = []
    for module in (owl_reasoner, owl_backend):
        monkeypatch.setattr(module, "_kb_consistent", lambda t, abox, *a, **k: asked.append(abox) or True)
    monkeypatch.setattr(owl_reasoner, "_require_available", lambda: object())
    if not tbox.data_property_domains:              # HermiT is not handed a data layer
        assert dl.external_concept_satisfiable(concept, tbox) is True
    assert owl_backend.external_concept_satisfiable(concept, tbox) is True
    for abox in asked:
        ((probe, asserted),) = abox.concept_assertions
        assert asserted == concept and probe not in taken
