"""The RDF/XML reader accounts for everything it meets: every attribute, every triple,
the declared kind at every position, and one name per IRI.

The expected values are derived by hand from the RDF 1.1 XML Syntax grammar (§7.2) and
from the W3C mapping of OWL 2 to RDF graphs (§3), as the comments say.
"""

import pytest

import unicode_logic_kit.dl as dl
from unicode_logic_kit.dl import Atomic, Bottom, Exists
from unicode_logic_kit.dl.owl_rdfxml import OwlRdfXmlSyntaxError, _assign_names, _read_triples, parse_owl_rdfxml

EX = "http://example.org/o#"
OWL = "http://www.w3.org/2002/07/owl#"
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
HEAD = """<?xml version="1.0"?>
<!DOCTYPE rdf:RDF [
  <!ENTITY ex "http://example.org/o#">
  <!ENTITY xsd "http://www.w3.org/2001/XMLSchema#">
  <!ENTITY owl "http://www.w3.org/2002/07/owl#">
  <!ENTITY rdf "http://www.w3.org/1999/02/22-rdf-syntax-ns#">
  <!ENTITY rdfs "http://www.w3.org/2000/01/rdf-schema#">
]>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#"
         xmlns:owl="http://www.w3.org/2002/07/owl#"
         xmlns:xsd="http://www.w3.org/2001/XMLSchema#"
         xmlns:ex="http://example.org/o#">
"""
VOCABULARY = """
<owl:Class rdf:about="&ex;A"/><owl:Class rdf:about="&ex;B"/><owl:Class rdf:about="&ex;C"/>
<owl:ObjectProperty rdf:about="&ex;p"/><owl:DatatypeProperty rdf:about="&ex;d"/>
<rdfs:Datatype rdf:about="&ex;T"/><owl:AnnotationProperty rdf:about="&ex;note"/>
"""


def document(body, vocabulary=True):
    return HEAD + (VOCABULARY if vocabulary else "") + body + "\n</rdf:RDF>\n"


def read(body, vocabulary=True, **options):
    return parse_owl_rdfxml(document(body, vocabulary), **options)


def below(expression):
    """A ⊑ the class expression."""
    return f'<owl:Class rdf:about="&ex;A"><rdfs:subClassOf>{expression}</rdfs:subClassOf></owl:Class>'


def restriction(prop, filler):
    return f'<owl:Restriction><owl:onProperty rdf:resource="&ex;{prop}"/>{filler}</owl:Restriction>'


SOME_B = restriction("p", '<owl:someValuesFrom rdf:resource="&ex;B"/>')
SOME_C = restriction("p", '<owl:someValuesFrom rdf:resource="&ex;C"/>')


# --------------------------------------------------------------------------- #
# One name per IRI.
# --------------------------------------------------------------------------- #

def test_a_local_name_that_is_another_iri_is_not_given_away_twice():
    # Without a base the relative IRI "Dog" is a name of its own, and so is <http://x.org/y#Dog>,
    # whose local name is Dog too. The document says Dog ⊑ Cat of the one and disjointness
    # from Cat of the other; both are satisfiable, one class with both axioms is empty.
    result = parse_owl_rdfxml(HEAD + """
      <owl:Class rdf:about="http://x.org/y#Cat"/>
      <owl:Class rdf:about="Dog"><rdfs:subClassOf rdf:resource="http://x.org/y#Cat"/></owl:Class>
      <owl:Class rdf:about="http://x.org/y#Dog"><owl:disjointWith rdf:resource="http://x.org/y#Cat"/></owl:Class>
    </rdf:RDF>""")
    assert result.iris == {"Cat": "http://x.org/y#Cat", "Dog": "Dog", "http://x.org/y#Dog": "http://x.org/y#Dog"}
    assert result.ok and result.accepted == 2
    for name in ("Dog", "http://x.org/y#Dog"):
        assert dl.concept_satisfiable(Atomic(name), result.tbox) is True


@pytest.mark.parametrize("mode", ["local", "iri"])
@pytest.mark.parametrize("iris", [
    ["Dog", "http://x.org/y#Dog"], ["http://x.org/y#Dog", "Dog"],
    ["a#Dog", "Dog", "http://x.org/Dog"], ["http://x.org/a", "http://y.org/a", "a", "b"],
    [OWL + "Thing", "http://x.org/Thing", "Thing"],
])
def test_the_names_are_one_to_one(iris, mode):
    names = _assign_names({iri: i for i, iri in enumerate(iris)}, mode)
    assert set(names) == set(iris) and len(set(names.values())) == len(iris)


@pytest.mark.parametrize("iri", ["owl:Nothing", "owl:Thing", "xsd:integer", "rdfs:Literal", "owl:topObjectProperty"])
def test_an_iri_spelled_like_a_built_in_name_is_not_the_built_in(iri):
    # RDF/XML expands no prefix in rdf:resource, so this is the IRI with the scheme owl
    # (xsd, rdfs), a class nobody says anything about. Read as owl:Nothing, A would be empty.
    result = read(f'<owl:Class rdf:about="&ex;A"><rdfs:subClassOf rdf:resource="{iri}"/></owl:Class>')
    assert not result.ok and result.accepted == 0 and result.tbox.inclusions == []
    (refusal,) = result.refused
    assert refusal.keyword == "IRI" and repr(iri) in refusal.reason and "full IRI" in refusal.reason
    # the expanded form is the built-in class
    whole = read('<owl:Class rdf:about="&ex;A"><rdfs:subClassOf rdf:resource="&owl;Nothing"/></owl:Class>')
    assert whole.ok and whole.tbox.inclusions == [(Atomic("A"), Bottom())]


@pytest.mark.parametrize("body", [
    '<owl:Class rdf:about="_:x"/>', '<owl:Class rdf:about="&ex;A"><rdfs:subClassOf rdf:resource="_:x"/></owl:Class>',
    '<rdf:Description rdf:about="&ex;A" rdf:type="_:x"/>',
])
def test_a_node_id_written_as_an_iri_is_no_rdf_xml(body):
    # An IRI reference has no colon in its first segment unless a scheme, which begins
    # with a letter, stands before it (RFC 3986, 4.2).
    with pytest.raises(OwlRdfXmlSyntaxError, match="nodeID"):
        read(body)


# --------------------------------------------------------------------------- #
# A reified axiom is an annotation OF a triple.
# --------------------------------------------------------------------------- #

def reified(source, prop, target, extra="<ex:note>why</ex:note>", kind="Axiom"):
    return (f"<owl:{kind}><owl:annotatedSource{source}<owl:annotatedProperty rdf:resource=\"{prop}\"/>"
            f"<owl:annotatedTarget{target}{extra}</owl:{kind}>")


def named(name):
    return f' rdf:resource="&ex;{name}"/>'


def nested(expression, element):
    return f">{expression}</owl:{element}>"


SUB = "&rdfs;subClassOf"
STATED = [
    ('<owl:Class rdf:about="&ex;A"><rdfs:subClassOf rdf:resource="&ex;B"/></owl:Class>',
     reified(named("A"), SUB, named("B")), 1),
    # the OWL API writes the class expression a second time under the annotation
    (below(SOME_B), reified(named("A"), SUB, nested(SOME_B, "annotatedTarget")), 1),
    (f'<owl:Class><owl:unionOf rdf:parseType="Collection"><rdf:Description rdf:about="&ex;A"/>{SOME_B}'
     f'</owl:unionOf><rdfs:subClassOf rdf:resource="&ex;C"/></owl:Class>',
     reified(nested(f'<owl:Class><owl:unionOf rdf:parseType="Collection"><rdf:Description rdf:about="&ex;A"/>'
                    f'{SOME_B}</owl:unionOf></owl:Class>', "annotatedSource"), SUB, named("C")), 1),
    # a declaration and an annotation can be annotated as well; neither is a logical axiom
    ("", reified(named("A"), "&rdf;type", ' rdf:resource="&owl;Class"/>'), 0),
    ('<owl:Class rdf:about="&ex;A"><ex:note>x</ex:note></owl:Class>',
     reified(named("A"), "&ex;note", ' rdf:datatype="&xsd;string">x</owl:annotatedTarget>'), 0),
]


@pytest.mark.parametrize("statement, annotation, axioms", STATED)
def test_an_annotated_axiom_is_the_axiom(statement, annotation, axioms):
    result = read(statement + annotation)
    assert result.ok, result.refused
    assert result.accepted == axioms
    # its annotation, and the annotation assertion of the last case, are counted
    assert result.annotations == 1 + ("<ex:note>x<" in statement)


@pytest.mark.parametrize("annotation", [
    reified(named("A"), SUB, named("B")),
    reified(named("A"), SUB, named("B"), extra=""),
    reified(named("A"), SUB, nested(SOME_B, "annotatedTarget")),
    reified(nested(SOME_B, "annotatedSource"), SUB, named("C")),
    reified(named("A"), "&ex;note", ">x</owl:annotatedTarget>", kind="Annotation"),
])
def test_an_annotation_of_an_axiom_nobody_states_is_reported(annotation):
    # In the mapping the pattern of an annotated axiom has the triple itself beside the
    # reification, so alone it is no axiom, and nothing else says that A is under B.
    result = read(annotation)
    assert not result.ok and result.accepted == 0 and result.annotations == 0
    (refusal,) = result.refused
    assert refusal.keyword in ("owl:Axiom", "owl:Annotation") and "not in the document" in refusal.reason
    assert "annotatedTarget" in refusal.text                   # the whole node is shown


def test_an_annotation_of_another_axiom_than_the_one_stated_is_reported():
    # A ⊑ ∃p.B is stated; what is annotated is A ⊑ ∃p.C.
    result = read(below(SOME_B) + reified(named("A"), SUB, nested(SOME_C, "annotatedTarget")))
    assert result.accepted == 1 and [r.keyword for r in result.refused] == ["owl:Axiom"]
    assert result.tbox.inclusions == [(Atomic("A"), Exists("p", Atomic("B")))]


def test_two_unnamed_individuals_are_not_copies_of_each_other():
    # p(A, _:x) is stated, and p(A, _:y) annotated: _:y is another individual.
    statement = '<rdf:Description rdf:about="&ex;a"><ex:p rdf:nodeID="x"/></rdf:Description>'
    result = read(statement + reified(named("a"), "&ex;p", ' rdf:nodeID="y"/>'))
    assert "owl:Axiom" in [r.keyword for r in result.refused]
    same = read(statement + reified(named("a"), "&ex;p", ' rdf:nodeID="x"/>'))
    assert "owl:Axiom" not in [r.keyword for r in same.refused]


@pytest.mark.parametrize("node, reason", [
    ('<owl:Axiom><owl:annotatedSource rdf:resource="&ex;A"/><ex:note>x</ex:note></owl:Axiom>',
     "0 values for owl:annotatedProperty"),
    (reified(named("A"), SUB, named("B"), extra='<owl:annotatedTarget rdf:resource="&ex;C"/>'),
     "2 values for owl:annotatedTarget"),
])
def test_a_reification_that_names_no_triple_is_reported(node, reason):
    result = read(node)
    (refusal,) = result.refused
    assert reason in refusal.reason


def test_a_refused_annotation_takes_no_axiom_with_it():
    # The annotated source is the node of an axiom of its own, ∃p.B ⊑ C, which stays read.
    body = ('<owl:Restriction rdf:nodeID="n"><owl:onProperty rdf:resource="&ex;p"/>'
            '<owl:someValuesFrom rdf:resource="&ex;B"/></owl:Restriction>'
            + reified(' rdf:nodeID="n"/>', SUB, named("A"))
            + '<rdf:Description rdf:nodeID="n"><rdfs:subClassOf rdf:resource="&ex;C"/></rdf:Description>')
    result = read(body)
    assert result.tbox.inclusions == [(Exists("p", Atomic("B")), Atomic("C"))]
    assert [r.keyword for r in result.refused] == ["owl:Axiom"]


# --------------------------------------------------------------------------- #
# The declared kind counts at every position.
# --------------------------------------------------------------------------- #

def negative(prop, target):
    return (f'<owl:NegativePropertyAssertion><owl:sourceIndividual rdf:resource="&ex;a"/>'
            f'<owl:assertionProperty rdf:resource="&ex;{prop}"/>{target}</owl:NegativePropertyAssertion>')


VALUE, INDIVIDUAL = "<owl:targetValue>v</owl:targetValue>", '<owl:targetIndividual rdf:resource="&ex;b"/>'


@pytest.mark.parametrize("body, reason", [
    # p is declared an object property and d a data property
    (negative("p", VALUE), "object property"),
    (negative("d", INDIVIDUAL), "data property"),
    ('<rdf:Description rdf:about="&ex;a"><ex:p>v</ex:p></rdf:Description>', "literal"),
    ('<rdf:Description rdf:about="&ex;a"><ex:d rdf:resource="&ex;b"/></rdf:Description>', "literal belongs"),
    # B is declared a class and T a datatype
    (below(restriction("d", '<owl:someValuesFrom rdf:resource="&ex;B"/>')), "the class"),
    (below(restriction("d", '<owl:allValuesFrom rdf:resource="&ex;B"/>')), "the class"),
    (below(restriction("p", '<owl:someValuesFrom rdf:resource="&ex;T"/>')), "the datatype"),
    (below(restriction("p", '<owl:someValuesFrom rdf:resource="&xsd;integer"/>')), "the datatype"),
    (below(restriction("d", '<owl:someValuesFrom rdf:resource="&owl;Thing"/>')), "the class"),
    ('<owl:Class rdf:about="&ex;A"><rdfs:subClassOf rdf:resource="&ex;T"/></owl:Class>', "the datatype"),
    ('<owl:Class rdf:about="&ex;A"><owl:disjointWith rdf:resource="&ex;T"/></owl:Class>', "the datatype"),
    ('<rdfs:Datatype rdf:about="&ex;T"><owl:equivalentClass rdf:resource="&ex;B"/></rdfs:Datatype>', "the class"),
    ('<owl:DatatypeProperty rdf:about="&ex;d"><rdfs:range rdf:resource="&ex;B"/></owl:DatatypeProperty>', "the class"),
    ('<owl:DatatypeProperty rdf:about="&ex;d"><rdfs:domain rdf:resource="&ex;T"/></owl:DatatypeProperty>',
     "the datatype"),
    ('<owl:ObjectProperty rdf:about="&ex;p"><rdfs:range rdf:resource="&ex;T"/></owl:ObjectProperty>', "the datatype"),
    ('<rdf:Description rdf:about="&ex;a"><ex:d rdf:datatype="&ex;B">v</ex:d></rdf:Description>', "the class"),
    ('<rdfs:Datatype rdf:about="&ex;T"><owl:unionOf rdf:parseType="Collection"><rdf:Description rdf:about="&ex;A"/>'
     '<rdf:Description rdf:about="&ex;B"/></owl:unionOf></rdfs:Datatype>', "the datatype"),
])
def test_a_declared_entity_at_a_position_of_another_kind_is_refused(body, reason):
    result = read(body)
    assert not result.ok and result.accepted == 0
    assert any(reason in r.reason and r.position == -1 for r in result.refused), result.refused
    result.to_kb()                                 # and what was accepted has an image


@pytest.mark.parametrize("body, axiom", [
    (negative("d", VALUE), "NegativeDataPropertyAssertion"),
    (negative("p", INDIVIDUAL), "NegativeObjectPropertyAssertion"),
    # an undeclared name is what its position makes it
    (negative("undeclared", VALUE), "NegativeDataPropertyAssertion"),
    (below(restriction("d", '<owl:someValuesFrom rdf:resource="&ex;Undeclared"/>')), "SubClassOf"),
    (below(restriction("p", '<owl:someValuesFrom rdf:resource="&ex;Undeclared"/>')), "SubClassOf"),
    # a class that is an individual as well is legal in OWL 2 (punning)
    ('<ex:B rdf:about="&ex;A"/>', "ClassAssertion"),
    ('<rdf:Description rdf:about="&ex;A"><ex:p rdf:resource="&ex;T"/></rdf:Description>', "ObjectPropertyAssertion"),
])
def test_an_entity_at_a_position_of_its_kind_is_read(body, axiom):
    result = read(body)
    assert result.ok and [a.keyword for a in result.axioms] == [axiom]


def test_a_name_declared_as_a_class_and_as_a_datatype_is_refused_at_either_position():
    both = '<rdfs:Datatype rdf:about="&ex;B"/>'
    for prop in ("p", "d"):
        result = read(both + below(restriction(prop, '<owl:someValuesFrom rdf:resource="&ex;B"/>')))
        assert [r.keyword for r in result.refused] == ["Declaration"] and result.accepted == 0


# --------------------------------------------------------------------------- #
# Every production of the grammar has its attributes, and no others.
# --------------------------------------------------------------------------- #

NODE = '<rdf:Description rdf:about="&ex;B"/>'


@pytest.mark.parametrize("inside", [
    # resourcePropertyElt: attributes == set(idAttr?)
    f'<rdfs:subClassOf rdf:resource="&ex;C">{NODE}</rdfs:subClassOf>',
    f'<rdfs:subClassOf rdf:nodeID="n">{NODE}</rdfs:subClassOf>',
    f'<rdfs:subClassOf rdfs:label="lost">{NODE}</rdfs:subClassOf>',
    f'<rdfs:subClassOf rdf:datatype="&xsd;string">{NODE}</rdfs:subClassOf>',
    f'<rdfs:subClassOf rdf:about="&ex;C">{NODE}</rdfs:subClassOf>',
    f'<rdfs:subClassOf resource="C">{NODE}</rdfs:subClassOf>',
    # parseType...PropertyElt: attributes == set(idAttr?, parseType)
    '<ex:note rdf:parseType="Resource" rdf:resource="&ex;C"/>',
    '<owl:unionOf rdf:parseType="Collection" rdf:nodeID="n"/>',
    '<ex:note rdf:parseType="Literal" rdf:datatype="&xsd;string">x</ex:note>',
    '<ex:note rdf:parseType="Other" ex:note="x">x</ex:note>',
    # emptyPropertyElt: rdf:about, rdf:li, rdf:Description ... are no property attributes
    '<rdfs:seeAlso rdf:about="&ex;B"/>', '<rdfs:seeAlso rdf:li="x"/>', '<rdfs:seeAlso rdf:Description="x"/>',
    '<rdfs:seeAlso rdf:bagID="x"/>',
    # literalPropertyElt: attributes == set(idAttr?, datatypeAttr?)
    '<rdfs:seeAlso rdf:resource="&ex;B">text</rdfs:seeAlso>', '<rdfs:seeAlso rdf:about="&ex;B">text</rdfs:seeAlso>',
    # a word of the syntax is no property element
    "<rdf:Description/>", "<rdf:about>x</rdf:about>", "<rdf:RDF/>",
    # a no-break space is text, not XML white space
    f"<rdfs:subClassOf>\u00a0{NODE}</rdfs:subClassOf>",
])
def test_what_the_grammar_has_no_place_for_is_a_syntax_error(inside):
    with pytest.raises(OwlRdfXmlSyntaxError):
        read(f'<owl:Class rdf:about="&ex;A">{inside}</owl:Class>')


@pytest.mark.parametrize("element", ['<rdf:li rdf:about="&ex;A"/>', '<rdf:RDF/>', '<rdf:nodeID/>',
                                     '<rdf:Description rdf:about="&ex;A" rdf:li="x"/>',
                                     '<rdf:Description rdf:about="&ex;A" rdf:aboutEach="x"/>'])
def test_a_word_of_the_syntax_is_no_node_element_and_no_attribute_of_one(element):
    with pytest.raises(OwlRdfXmlSyntaxError):
        read(element)


@pytest.mark.parametrize("inside, objects", [
    (f'<ex:x rdf:ID="s" xml:lang="en" xml:base="http://b.org/">{NODE}</ex:x>', [EX + "B"]),
    ('<ex:x rdf:parseType="Collection" xml:space="preserve"/>',
     ["http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"]),
    ('<ex:x rdf:resource="&ex;B" xml:lang="en"/>', [EX + "B"]),
])
def test_an_attribute_of_xml_itself_is_allowed_everywhere(inside, objects):
    triples = _read_triples(document(f'<rdf:Description rdf:about="&ex;A">{inside}</rdf:Description>', False))
    assert [o for s, p, o in triples if p == EX + "x"] == objects


# --------------------------------------------------------------------------- #
# The type triples OWL 1 wrote beside a more specific one.
# --------------------------------------------------------------------------- #

def typed(name, *types):
    return f'<rdf:Description rdf:about="&ex;{name}">' + "".join(
        f'<rdf:type rdf:resource="&{t}"/>' for t in types) + "</rdf:Description>"


PROPERTY = "rdf;Property"


@pytest.mark.parametrize("body, accepted", [
    (typed("X", "owl;Class", "rdfs;Class"), 0),
    (typed("X", "rdfs;Class", "rdfs;Datatype"), 0),
    (typed("X", PROPERTY, "owl;ObjectProperty"), 0), (typed("X", "owl;DatatypeProperty", PROPERTY), 0),
    (typed("X", "owl;AnnotationProperty", PROPERTY), 0), (typed("X", "owl;OntologyProperty", PROPERTY), 0),
    (typed("X", "owl;TransitiveProperty", PROPERTY), 1),
    (typed("X", "owl;InverseFunctionalProperty", PROPERTY), 1),
    (typed("X", "owl;ObjectProperty", "owl;SymmetricProperty", PROPERTY), 1),
    (typed("X", "owl;ObjectProperty", "owl;FunctionalProperty", PROPERTY), 1),
    (below('<owl:Class>' + SOME_B[len("<owl:Restriction>"):-len("</owl:Restriction>")]
           + '<rdf:type rdf:resource="&owl;Restriction"/></owl:Class>'), 1),
    (below('<owl:Restriction><rdf:type rdf:resource="&rdfs;Class"/>' + SOME_B[len("<owl:Restriction>"):]), 1),
])
def test_a_type_a_more_specific_one_makes_redundant_is_read_with_it(body, accepted):
    result = read(body)
    assert result.ok, result.refused
    assert result.accepted == accepted
    plain = "\n".join(line for line in [body.replace('<rdf:type rdf:resource="&rdf;Property"/>', "")
                                        .replace('<rdf:type rdf:resource="&rdfs;Class"/>', "")])
    assert read(plain).functional_text == result.functional_text       # it says nothing more


@pytest.mark.parametrize("body", [typed("X", "rdfs;Class"), typed("X", PROPERTY),
                                  typed("X", "owl;SymmetricProperty", PROPERTY),
                                  typed("X", "owl;ReflexiveProperty", PROPERTY)])
def test_the_general_type_alone_declares_nothing(body):
    # rdfs:Class is no class declaration of OWL 2, and rdf:Property leaves the kind open. Table 5
    # of the mapping removes rdf:Property beside seven types, and these two are not among them.
    result = read(body)
    assert not result.ok and [r.keyword for r in result.refused] == ["rdf:type"]


# --------------------------------------------------------------------------- #
# White space and numbers of the literals the mapping reads itself.
# --------------------------------------------------------------------------- #

def at_most(lexical):
    return below(restriction("p", f'<owl:maxCardinality rdf:datatype="&xsd;nonNegativeInteger">{lexical}'
                                  f'</owl:maxCardinality>'))


@pytest.mark.parametrize("lexical, number", [("2", 2), (" 2\n", 2), ("+2", 2), ("007", 7), ("-0", 0)])
def test_a_cardinality_is_read_by_its_value(lexical, number):
    assert read(at_most(lexical)).tbox.inclusions == [(Atomic("A"), dl.AtMost(number, "p", dl.Top()))]


@pytest.mark.parametrize("lexical", ["\u00a02", "٣", "-2", "2.0", "", "9" * 5000], ids=lambda t: t[:4])
def test_a_cardinality_that_is_no_number_is_refused(lexical):
    result = read(at_most(lexical))
    assert [r.keyword for r in result.refused] == ["owl:maxCardinality"] and result.accepted == 0


@pytest.mark.parametrize("lexical, deprecated", [("true", True), (" 1 ", True), ("\u00a0true", False), ("false", False)])
def test_the_truth_value_of_deprecated_is_read_with_xsd_white_space(lexical, deprecated):
    result = read(f'<owl:Class rdf:about="&ex;A"><owl:deprecated rdf:datatype="&xsd;boolean">{lexical}'
                  f'</owl:deprecated></owl:Class>')
    assert result.deprecated == (("A",) if deprecated else ())
