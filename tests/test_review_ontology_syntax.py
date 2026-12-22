"""What the three concept syntaxes (Functional-Style, Manchester, glyphs) take for a
comment, a number, a datatype and a name; how long a flat list may be; and what a refusal
recommends.

The grammars are the W3C documents: OWL 2 Structural Specification §2.1 (white space,
comments, the terminals), Manchester Syntax §2. Every expected value is derived from
them by hand in a comment.
"""

import inspect
import re
import sys

import pytest

import unicode_logic_kit.dl as dl
from unicode_logic_kit.dl import (
    And, Atomic, AtLeast, AtMost, DataAtLeast, DataAtMost, DataComplementOf, DataExists,
    DataForAll, DataHasValue, DataIntersectionOf, DataOneOf, Datatype, DatatypeRestriction,
    DataUnionOf, Exists, ForAll, HasValue, InverseRole, Literal, Nominal, Not, Or, TBox,
    owl_functional,
)
from unicode_logic_kit.dl._folding import FLAT_CHAIN_LIMIT, operands
from unicode_logic_kit.dl.owl_functional import (
    OwlFunctionalSyntaxError, OwlFunctionalUnsupportedError, RefusedAxiom,
    parse_owl_functional, parse_owl_functional_axioms, parse_owl_functional_class_expression,
    to_owl_functional, to_owl_functional_class_expression,
)
from unicode_logic_kit.dl.owl_manchester import (
    ManchesterSyntaxError, parse_manchester, parse_manchester_axiom,
    parse_manchester_data_range, parse_manchester_literal, parse_manchester_role_axiom,
    role_axiom_to_manchester, to_manchester,
)
from unicode_logic_kit.dl.parser import ConceptSyntaxError, parse_concept

A, B, C = Atomic("A"), Atomic("B"), Atomic("C")
INTEGER = Datatype("xsd:integer")


# --------------------------------------------------------------------------- #
# Comments: '#' to the end of the line, wherever white space may stand; not inside
# <...>, not inside "...".
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("text, concept", [
    ("ObjectIntersectionOf(A # the first ) one\n B)", And(A, B)),
    ("# before\nObjectIntersectionOf( A B ) # after, and no line end", And(A, B)),
    # the word A ends where the comment begins
    ("ObjectIntersectionOf(A#not a name\r\nB)", And(A, B)),
    # what a comment says is not read, an open string and an open IRI included
    ("ObjectComplementOf(# \"open <open (\n A)", Not(A)),
    ("ObjectSomeValuesFrom(<http://x.org/o#r> A)", Exists("http://x.org/o#r", A)),
    ('DataHasValue(d "5 # 6"^^xsd:string)', DataHasValue("d", Literal("5 # 6", "xsd:string"))),
])
def test_a_comment_in_functional_style_is_white_space(text, concept):
    assert parse_owl_functional_class_expression(text) == concept


@pytest.mark.parametrize("text, concept", [
    ("A # or C\n and B", And(A, B)),
    ("# before\nA and B # after", And(A, B)),
    ("A#not a name\r\nand B", And(A, B)),
    ("not # \"open <open (\n A", Not(A)),
    ("<http://x.org/o#r> some A", Exists("http://x.org/o#r", A)),
    ('d value "5 # 6"', DataHasValue("d", Literal("5 # 6", "xsd:string"))),
])
def test_a_comment_in_manchester_syntax_is_white_space(text, concept):
    assert parse_manchester(text) == concept


def test_a_commented_out_axiom_is_no_axiom():
    # Only the second line is an axiom: the first is a comment from its '#' on.
    tbox, abox = parse_owl_functional("Ontology(\n# SubClassOf(A B)\nSubClassOf(B C) # C\n)")
    assert tbox.inclusions == [(B, C)] and abox == dl.ABox()


@pytest.mark.parametrize("name", ["ex:a#b", "http://x.org/o#A", "#", "#a", "a#"])
def test_a_name_with_the_comment_sign_is_written_so_that_it_is_no_comment(name):
    # Bare it would open a comment. In Functional-Style <...> carries it; a Manchester
    # <...> is an IRI only with a scheme, so without one the name has no spelling.
    text = to_owl_functional_class_expression(And(Atomic(name), B))
    assert text == f"ObjectIntersectionOf(<{name}> B)"
    assert parse_owl_functional_class_expression(text) == And(Atomic(name), B)
    if ":" in name:
        assert to_manchester(And(Atomic(name), B)) == f"<{name}> and B"
        assert parse_manchester(f"<{name}> and B") == And(Atomic(name), B)
    else:
        with pytest.raises(ValueError, match="comment"):
            to_manchester(And(Atomic(name), B))


# --------------------------------------------------------------------------- #
# Manchester's datatype keywords: Datatype ::= datatypeIRI | 'integer' | 'decimal' |
# 'float' | 'string', in every production that has a Datatype.
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("keyword", ["integer", "decimal", "float", "string"])
def test_a_datatype_keyword_is_the_xsd_datatype_of_that_name(keyword):
    datatype = Datatype(f"xsd:{keyword}")
    assert parse_manchester_data_range(keyword) == datatype
    assert parse_manchester_data_range(f"not {keyword} or {keyword}") == \
        DataUnionOf((DataComplementOf(datatype), datatype))
    for text, concept in {
            f"d some {keyword}": DataExists("d", datatype),
            f"d only ({keyword} and {keyword})": DataForAll("d", DataIntersectionOf((datatype, datatype))),
            f"d min 2 {keyword}": DataAtLeast(2, "d", datatype),
            f"d max 2 {keyword}": DataAtMost(2, "d", datatype),
            f"d exactly 2 {keyword}": And(DataAtLeast(2, "d", datatype), DataAtMost(2, "d", datatype)),
            f"A and d some not {keyword}": And(A, DataExists("d", DataComplementOf(datatype))),
    }.items():
        assert parse_manchester(text) == concept, text


@pytest.mark.parametrize("keyword, lexical", [("integer", "5"), ("decimal", "5.5"), ("string", "five")])
def test_a_datatype_keyword_types_a_literal(keyword, lexical):
    # typedLiteral ::= lexicalValue '^^' Datatype
    literal = Literal(lexical, f"xsd:{keyword}")
    assert parse_manchester_literal(f'"{lexical}"^^{keyword}') == literal
    assert parse_manchester(f'd value "{lexical}"^^{keyword}') == DataHasValue("d", literal)


def test_a_datatype_keyword_takes_a_facet():
    # datatypeRestriction ::= Datatype '[' facet restrictionValue ... ']'
    assert parse_manchester_data_range("integer[>= 18]") == DatatypeRestriction(
        INTEGER, (("xsd:minInclusive", Literal("18", "xsd:integer")),))


@pytest.mark.parametrize("text", ["integer", "A and string", "r some (A or decimal)", "not float and A"])
def test_a_datatype_keyword_where_a_class_stands_is_refused(text):
    with pytest.raises(ManchesterSyntaxError):
        parse_manchester(text)


def test_a_name_spelled_like_a_datatype_keyword_is_an_ordinary_name_elsewhere():
    # Functional-Style and the glyphs have no such keyword; Manchester has no spelling.
    assert parse_owl_functional_class_expression("ObjectSomeValuesFrom(r integer)") == \
        Exists("r", Atomic("integer"))
    assert parse_concept("∃r.integer") == Exists("r", Atomic("integer"))
    for concept in (Exists("r", Atomic("integer")), Exists("integer", A), HasValue("r", "integer")):
        with pytest.raises(ValueError, match="'integer' cannot be written"):
            to_manchester(concept)


# --------------------------------------------------------------------------- #
# A node ID names no entity: '_:x' says "some individual".
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("axiom", [
    "SubClassOf(_:x A)", "SubClassOf(A ObjectHasValue(r _:x))", "SubClassOf(A ObjectSomeValuesFrom(_:r A))",
    "ClassAssertion(A _:x)", "ObjectPropertyAssertion(r a _:x)", "ObjectPropertyAssertion(r _:x a)",
    "DataPropertyAssertion(d _:x \"1\")", "SameIndividual(a _:x)", "DifferentIndividuals(_:x a)",
    "SubObjectPropertyOf(_:r s)", "SubClassOf(A DataSomeValuesFrom(d _:t))",
])
def test_an_anonymous_individual_is_not_read_as_a_named_one(axiom):
    with pytest.raises(OwlFunctionalUnsupportedError, match="_:"):
        parse_owl_functional(f"Ontology({axiom})")
    # and the lenient reader reports the one axiom and goes on
    document = parse_owl_functional_axioms(f"Ontology({axiom} SubClassOf(B C))")
    assert [r.text for r in document.refused] == [axiom] and document.accepted == 1


@pytest.mark.parametrize("text", ["r value _:x", "_:x", "A and _:x", "_:r some A", "d some _:t", "r some {_:x}"])
def test_a_node_id_is_refused_in_manchester_syntax(text):
    with pytest.raises(ManchesterSyntaxError, match="_:"):
        parse_manchester(text)


@pytest.mark.parametrize("axiom", ["_:r Domain: A", "r SubPropertyOf: _:s", "r InverseOf: _:s"])
def test_a_node_id_is_refused_in_a_manchester_role_axiom(axiom):
    with pytest.raises(ManchesterSyntaxError, match="_:"):
        parse_manchester_role_axiom(axiom)


# --------------------------------------------------------------------------- #
# nonNegativeInteger is a run of the digits 0-9.
# --------------------------------------------------------------------------- #

READERS = [
    (parse_concept, "≥{} r.A", ConceptSyntaxError),
    (parse_concept, "≤{} r.A", ConceptSyntaxError),
    (parse_manchester, "r min {} A", ManchesterSyntaxError),
    (parse_manchester, "r exactly {} A", ManchesterSyntaxError),
    (parse_manchester, "d max {} xsd:integer", ManchesterSyntaxError),
    (parse_owl_functional_class_expression, "ObjectMinCardinality({} r A)", OwlFunctionalSyntaxError),
    (parse_owl_functional_class_expression, "DataMaxCardinality({} d)", OwlFunctionalSyntaxError),
]


@pytest.mark.parametrize("reader, text, error", READERS)
@pytest.mark.parametrize("digits", ["²", "1²", "①", "٣", "१", "３", "-1", "+1", "1.0", "x", "9" * 5000],
                         ids=lambda d: d[:4])
def test_a_number_that_is_no_run_of_ascii_digits_is_a_syntax_error(reader, text, error, digits):
    # (the glyphs read '1.0' as a number, a dot and a role: another message, one type)
    with pytest.raises(error, match="non-negative integer|role name"):
        reader(text.format(digits))


@pytest.mark.parametrize("reader, text, error", READERS)
@pytest.mark.parametrize("digits, number", [("0", 0), ("3", 3), ("007", 7), ("12", 12)])
def test_a_run_of_ascii_digits_is_the_number_it_spells(reader, text, error, digits, number):
    concept = reader(text.format(digits))
    assert (concept.left if isinstance(concept, And) else concept).n == number


# --------------------------------------------------------------------------- #
# A flat list is not a nesting: its length is no matter of the interpreter's stack.
# --------------------------------------------------------------------------- #

NAMES = [f"C{i}" for i in range(600)]
MEMBERS = [Atomic(name) for name in NAMES]


def _depth(concept, connective):
    return 1 + max(_depth(concept.left, connective), _depth(concept.right, connective)) \
        if isinstance(concept, connective) else 0


@pytest.fixture
def shallow_stack():
    before = sys.getrecursionlimit()
    sys.setrecursionlimit(len(inspect.stack(0)) + 160)
    yield
    sys.setrecursionlimit(before)


@pytest.mark.parametrize("connective, glyph, word, keyword", [
    (Or, " ⊔ ", " or ", "ObjectUnionOf"), (And, " ⊓ ", " and ", "ObjectIntersectionOf")])
def test_a_flat_list_of_600_classes_is_read_written_and_translated(
        connective, glyph, word, keyword, shallow_stack):
    texts = {parse_concept: glyph.join(NAMES), parse_manchester: word.join(NAMES),
             parse_owl_functional_class_expression: f"{keyword}({' '.join(NAMES)})"}
    read = [reader(text) for reader, text in texts.items()]
    concept = read[0]
    assert read == [concept] * 3                              # one tree in all three
    assert operands(concept, connective) == MEMBERS           # the list, in its order
    assert _depth(concept, connective) == 10                  # 2^9 < 600 <= 2^10
    # each flat text is the one its tree is written as
    assert concept.to_unicode() == texts[parse_concept]
    assert to_manchester(concept) == texts[parse_manchester]
    assert parse_owl_functional_class_expression(
        to_owl_functional_class_expression(concept)) == concept
    # an element that is in all of the classes is in their union and intersection
    assert dl.concept_satisfiable(concept) is True
    assert dl.concept_satisfiable(And(concept, Not(concept))) is False
    dl.kb_to_fol(TBox().add(concept, A)).formula.to_unicode_str()


def test_a_flat_data_list_of_600_members_is_read_written_and_translated(shallow_stack):
    # DataOneOf is a list in the tree already; its image is a disjunction of 600 equations.
    numbers = " ".join(f'"{i}"^^xsd:integer' for i in range(600))
    text = f"DataSomeValuesFrom(d DataOneOf({numbers}))"
    concept = parse_owl_functional_class_expression(text)
    assert concept == DataExists("d", DataOneOf(tuple(
        Literal(str(i), "xsd:integer") for i in range(600))))
    assert to_owl_functional_class_expression(concept) == text
    assert parse_manchester(to_manchester(concept)) == concept
    dl.kb_to_fol(TBox().add(A, concept)).formula.to_unicode_str()


@pytest.mark.parametrize("length", [2, 3, FLAT_CHAIN_LIMIT])
def test_a_short_chain_folds_to_the_left(length):
    expected = MEMBERS[0]
    for member in MEMBERS[1:length]:
        expected = Or(expected, member)
    assert parse_concept(" ⊔ ".join(NAMES[:length])) == expected
    assert parse_manchester(" or ".join(NAMES[:length])) == expected
    assert parse_owl_functional_class_expression(f"ObjectUnionOf({' '.join(NAMES[:length])})") == expected


def _left(items):
    tree = items[0]
    for item in items[1:]:
        tree = Or(tree, item)
    return tree


def _right(items):
    tree = items[-1]
    for item in items[-2::-1]:
        tree = Or(item, tree)
    return tree


@pytest.mark.parametrize("length", [FLAT_CHAIN_LIMIT - 1, FLAT_CHAIN_LIMIT, FLAT_CHAIN_LIMIT + 1, 70])
@pytest.mark.parametrize("build", [_left, _right], ids=["left", "right"])
def test_a_hand_built_chain_of_any_shape_reads_back_as_itself(build, length):
    # A tree the readers would not build from the flat text needs parentheses somewhere;
    # which, is the writer's business, that it reads back as the same tree is the contract.
    concept = And(build(MEMBERS[:length]), A)
    assert parse_concept(concept.to_unicode()) == concept
    assert parse_manchester(to_manchester(concept)) == concept
    assert parse_owl_functional_class_expression(to_owl_functional_class_expression(concept)) == concept


# --------------------------------------------------------------------------- #
# What the Manchester writer prints is derivable from the W3C grammar:
#   primary     ::= ['not'] ( restriction | atomic )
#   dataPrimary ::= ['not'] dataAtomic
#   integerLiteral ::= [sign] digits,  decimalLiteral ::= [sign] digits '.' digits
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("concept, text", [
    (Not(Not(A)), "not (not A)"),
    (Not(Not(Exists("r", A))), "not (not r some A)"),
    (Exists("r", Not(Not(A))), "r some not (not A)"),
    (And(Not(Not(A)), B), "not (not A) and B"),
    (Not(ForAll("r", Not(A))), "not r only not A"),        # one 'not' per primary each
    (Not(And(A, B)), "not (A and B)"),
    (DataExists("d", DataComplementOf(DataComplementOf(INTEGER))), "d some not (not xsd:integer)"),
])
def test_a_double_negation_is_written_with_parentheses(concept, text):
    assert to_manchester(concept) == text
    assert parse_manchester(text) == concept


@pytest.mark.parametrize("lexical, written", [
    ("5", '5'), ("-5.25", "-5.25"), ("+0.5", "+0.5"),
    (".5", '".5"^^xsd:decimal'), ("-.5", '"-.5"^^xsd:decimal'), ("5.", '"5."^^xsd:decimal'),
])
def test_a_facet_bound_is_a_bare_numeral_only_when_the_grammar_has_it(lexical, written):
    datatype = "xsd:decimal" if "." in lexical else "xsd:integer"
    bound = DatatypeRestriction(Datatype(datatype), (("xsd:minInclusive", Literal(lexical, datatype)),))
    text = to_manchester(DataExists("d", bound))
    assert text == f"d some {datatype}[>= {written}]"
    assert parse_manchester(text) == DataExists("d", bound)


# --------------------------------------------------------------------------- #
# A remedy a refusal names accepts what was refused.
# --------------------------------------------------------------------------- #

ELSEWHERE = "dl.to_owl_functional_class_expression"


@pytest.mark.parametrize("concept", [
    Exists("r", Atomic("a b")), ForAll("and", A), HasValue("r", "a(b"), HasValue("r", "5"),
    Atomic("integer"), AtLeast(2, "r", Atomic("a,b")),               # <...> carries each of these
    Exists("r", Nominal("5")), Exists("r", Nominal("a b")),          # no nominals there
    Exists(InverseRole("r"), Atomic("a b")), Exists(InverseRole("a b"), A),   # no inverse roles
    Atomic("a>b c"), Exists("r", Atomic("<http://x.org/a>")),        # no '>' in a bracket
    Atomic("owl:Thing"), Atomic("http://www.w3.org/2002/07/owl#Nothing"),
    DataExists("a b", INTEGER), Exists("r", Atomic("xsd:integer")),
])
def test_the_other_writer_is_named_exactly_when_it_takes_the_concept(concept):
    with pytest.raises(ValueError) as refusal:
        to_manchester(concept)
    try:
        accepts = parse_owl_functional_class_expression(
            to_owl_functional_class_expression(concept)) == concept
    except (ValueError, TypeError):
        accepts = False
    assert (ELSEWHERE in str(refusal.value)) is accepts, str(refusal.value)
    assert re.search(r"[Rr]ename (it|the class|this one)", str(refusal.value))


@pytest.mark.parametrize("name, constructor", [
    ("owl:Thing", "dl.Top()"), ("http://www.w3.org/2002/07/owl#Thing", "dl.Top()"),
    ("owl:Nothing", "dl.Bottom()"), ("http://www.w3.org/2002/07/owl#Nothing", "dl.Bottom()")])
def test_a_class_with_a_built_in_name_is_sent_to_the_constructor_it_means(name, constructor):
    with pytest.raises(ValueError) as refusal:
        to_manchester(Exists("r", Atomic(name)))
    assert constructor in str(refusal.value)
    assert parse_manchester(f"r some {name}" if ":" == name[3] else f"r some <{name}>") == \
        Exists("r", eval(constructor))


@pytest.mark.parametrize("axiom", [("subproperty", "a b", "r"), ("domain", "r", Atomic("a b")),
                                   ("transitive", "and"), ("range", "r", Nominal("a b"))])
def test_the_remedy_for_a_role_axiom_takes_the_axiom(axiom):
    with pytest.raises(ValueError) as refusal:
        role_axiom_to_manchester(*axiom)
    message = str(refusal.value)
    if isinstance(axiom[-1], Nominal):                      # Functional-Style has none either
        assert "to_owl_functional" not in message and "Rename it." in message
        return
    assert "with dl.to_owl_functional" in message
    tbox = TBox()
    {"subproperty": tbox.add_role_inclusion, "domain": tbox.add_role_domain,
     "transitive": tbox.add_transitive_role}[axiom[0]](*axiom[1:])
    assert parse_owl_functional(to_owl_functional(tbox, dl.ABox()))[0] == tbox


def _empty_data_property_refusals():
    yield lambda: parse_owl_functional("Ontology(SubDataPropertyOf(P owl:bottomDataProperty))")
    yield lambda: parse_manchester_role_axiom("P SubPropertyOf: owl:bottomDataProperty")
    yield lambda: TBox().add_data_property_inclusion("P", "owl:bottomDataProperty")


@pytest.mark.parametrize("refused", list(_empty_data_property_refusals()),
                         ids=["functional-style", "manchester", "builder"])
def test_the_remedy_for_an_empty_data_property_says_that_it_is_empty(refused):
    with pytest.raises(ValueError) as refusal:
        refused()
    message = str(refusal.value)
    # the axiom is taken out of the message and read, whichever syntax it is written in
    functional = re.search(r"SubClassOf\(owl:Thing \w+\([^()]*\)\)", message)
    manchester = re.search(r"'(owl:Thing SubClassOf [^']*)'", message)
    builder = re.search(r"dl\.TBox\.add\((dl\.Top\(\), .*?\)\))\)", message)
    if functional:
        tbox = parse_owl_functional(f"Ontology({functional[0]})")[0]
    elif manchester:
        _, sub, sup = parse_manchester_axiom(manchester[1])
        tbox = TBox().add(sub, sup)
    else:
        tbox = TBox().add(*eval(builder[1]))
    # Beside one fact about P the knowledge base has no model, and without it it has one.
    fact = dl.ABox().assert_data("a", "P", Literal("1", "xsd:integer"))
    from unicode_logic_kit import api
    from unicode_logic_kit.fol.nodes import Not as Negation
    for abox, verdict in ((fact, "proved"), (dl.ABox().assert_concept("a", A), "refuted")):
        kb = dl.kb_to_fol(tbox, abox)
        assert api.prove(Negation(kb.formula), kb.axioms, timeout=10000).status == verdict


# --------------------------------------------------------------------------- #
# The documentation's examples do what it says of them.
# --------------------------------------------------------------------------- #

def test_the_consistency_check_the_reader_documents_asks_about_the_whole_document():
    # a is an A and A is empty: inconsistent, and only the TBox and the ABox together say so.
    doc = parse_owl_functional_axioms("Ontology(SubClassOf(A owl:Nothing) ClassAssertion(A a))")
    calls = re.findall(r"``(dl\.abox_consistent\(.*?\))``", inspect.getdoc(parse_owl_functional_axioms))
    assert calls
    for call in calls:
        assert eval(call, {"dl": dl, "doc": doc}) is False, call


@pytest.mark.parametrize("text", [
    owl_functional.__doc__, inspect.getdoc(parse_owl_functional_axioms), inspect.getdoc(RefusedAxiom)],
    ids=["module", "lenient reader", "RefusedAxiom"])
def test_the_construct_the_documentation_calls_refused_is_refused(text):
    examples = {"HasKey": "HasKey(A (r) ())", "ObjectHasSelf": "SubClassOf(A ObjectHasSelf(r))"}
    named = [word for word in examples if word in text]
    assert named
    for word in named:
        document = f"Ontology({examples[word]} SubClassOf(B C))"
        with pytest.raises(OwlFunctionalUnsupportedError, match=word):
            parse_owl_functional(document)
        read = parse_owl_functional_axioms(document)
        assert [r.keyword for r in read.refused] == [word] and read.accepted == 1


@pytest.mark.parametrize("text, reads", [
    ("r Self", None), ("inverse r some A", None), ("r some {a}", None), ("r value _:x", None),
    ('d some xsd:string[length 3]', None), ('d some xsd:string[pattern "a*"]', None),
    ('d some xsd:string[>= "a"]', None),
    ("r min 2 A", AtLeast(2, "r", A)), ("r max 2 A", AtMost(2, "r", A)), ("r value a", HasValue("r", "a")),
    ("d some xsd:integer[>= 1]", DataExists("d", DatatypeRestriction(
        INTEGER, (("xsd:minInclusive", Literal("1", "xsd:integer")),)))),
])
def test_what_the_manchester_reader_documents_as_refused_and_as_read(text, reads):
    # the Raises section names Self, inverse, nominals, anonymous individuals and the
    # facets without an image, and none of the constructs the reader has a concept for
    raises = inspect.getdoc(parse_manchester).split("Raises:")[1]
    assert all(word in raises for word in ("Self", "inverse", "nominals", "anonymous", "length", "pattern"))
    assert not any(word in raises for word in ("cardinalit", "``value``"))
    if reads is not None:
        assert parse_manchester(text) == reads
    else:
        with pytest.raises(ManchesterSyntaxError):
            parse_manchester(text)
