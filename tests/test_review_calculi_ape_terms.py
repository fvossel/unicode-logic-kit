"""APE's printed terms are read and written by Prolog's lexical rules, and rewritten token by token.

The texts are what APE at the pinned commit prints (each was obtained from it), except where a test
says that its text is malformed.
"""

import pytest

from unicode_logic_kit.ace import map_ace_drs, parse_ape_drs
from unicode_logic_kit.ace.drs_reader import AceAtom, AceDrsUnreadError, AceNamed, AceReal, AceString, AceVar
from unicode_logic_kit.ace.mapping import condition_statistics
from unicode_logic_kit.ace.runner import _has_reified_object, _parse_ape_xml, _repair_ape_tptp
from unicode_logic_kit.fol.tptp_input import parse_tptp


def _first(text):
    return parse_ape_drs(text).conditions[0]


@pytest.mark.parametrize("printed, value", [
    (r"'it\'s'", "it's"),               # John enters "it's".
    (r"'x\ty'", "x\ty"),                # a tab
    ("'a b'", "a b"),
    ("''", ""),
    ("'[]'", "[]"),
    ("+", "+"),
    ("abc", "abc"),
    ("'5-ring'", "5-ring"),
    ("café", "café"),                   # a letter, so no quotes
    ("'Éclair'", "Éclair"),             # an uppercase letter starts a variable, so quotes
    (r"'back\\slash'", "back\\slash"),
])
def test_an_atom_is_read_and_printed_back_as_prolog_writes_it(printed, value):
    text = f"drs([A],[predicate(A,enter,named('John'),string({printed}))-1/2])"
    drs = parse_ape_drs(text)
    assert drs.conditions[0].args[3] == AceString(value)
    assert drs.render() == text


@pytest.mark.parametrize("printed, value", [
    (r"'it''s'", "it's"), (r"'\x41\'", "A"), (r"'\101\'", "A"), (r"'\u00e9'", "é"), ("'a\\\nb'", "ab"),
])
def test_the_other_escapes_of_a_quoted_atom_are_undone(printed, value):
    assert _first(f"drs([A],[p(A,string({printed}))])").args[1] == AceString(value)


def test_an_escape_prolog_does_not_have_is_refused():
    with pytest.raises(AceDrsUnreadError, match="escape"):
        parse_ape_drs(r"drs([A],[p(A,string('\q'))])")


@pytest.mark.parametrize("condition", [
    AceAtom("property", (AceVar("A"), "fond-of", "pos", AceNamed("Mary")), 1, 3),
    AceAtom("object", (AceVar("A"), "Éclair", "countable", "na", "eq", 1), 1, 4),
    AceAtom("odd functor", (AceVar("A"), "drs", "", "X"), 1, None),
])
def test_what_is_rendered_reads_back_as_the_same_term(condition):
    # unquoted, fond-of would be the three tokens fond, -, of
    assert _first(f"drs([A],[{condition.render()}])") == condition


def test_a_float_with_an_exponent_is_one_number():
    text = "drs([A,B],[object(A,number,countable,na,eq,1)-1/4,predicate(B,be,A,real(1.0e-5))-2/2])"
    drs = parse_ape_drs(text)
    assert drs.conditions[1].args[3] == AceReal(0.00001)
    assert drs.render() == text
    assert _first("drs([],[p(real(1.5E+3))])").args == (AceReal(1500.0),)
    with pytest.raises(AceDrsUnreadError):                  # 16 digits: no float is told from its neighbour
        parse_ape_drs("drs([],[p(real(1.234567890123456e-5))])")
    with pytest.raises(AceDrsUnreadError):                  # refused before a billion digits are written
        parse_ape_drs("drs([],[p(real(1.0e999999999))])")


@pytest.mark.parametrize("malformed", [
    "drs([A B],[p(A)])", "drs([A,],[p(A)])", "drs([,A],[p(A)])",
    "drs([A],[p(A) q(A)])", "drs([A],[p(A),])", "drs([A],[p(A,,A)])",
    "drs([A],[p(A,)])", "drs([A],[p(A man)])", "drs([A],[p(1.0 e -5)])", "drs([A] [p(A)])",
])
def test_the_commas_between_elements_are_not_optional(malformed):
    with pytest.raises(AceDrsUnreadError):
        parse_ape_drs(malformed)


@pytest.mark.parametrize("digit", list("²③٣３"))
def test_a_number_is_written_with_the_ten_ascii_digits(digit):
    for text in (f"drs([A],[p(A,{digit})])", f"drs([A],[p(A,1{digit})])", f"drs([A],[p(A)-{digit}/1])",
                 f"drs([A],[p(A,real(1.{digit}))])"):
        with pytest.raises(AceDrsUnreadError):
            parse_ape_drs(text)
    assert _first(f"drs([A],[p(A,'{digit}')])").args[1] == digit        # as a quoted name it is fine
    assert _first(f"drs([A],[p(A,'{digit}')])").render() == f"p(A,'{digit}')"
    xml = f'<apeResult><messages><message importance="error" type="word" sentence="{digit}" ' \
          f'token="2" value="v" repair=""/></messages></apeResult>'
    message = _parse_ape_xml(xml)[2][0]
    assert (message.sentence, message.token) == (None, 2)


def test_empty_lists_need_no_comma():
    assert parse_ape_drs("drs([],[])").render() == "drs([],[])"


def test_a_statistic_counts_arguments_and_not_the_commas_of_a_name():
    # predicate has four arguments; the string holds two commas and a bracket
    mapping = map_ace_drs(parse_ape_drs(
        "drs([A],[predicate(A,enter,named('John'),string('a,b(,'))-1/2])"))
    assert condition_statistics([mapping]) == {("predicate/4", "mapped", ""): 1}


# --------------------------------------------------------------------------- #
# The TPTP side
# --------------------------------------------------------------------------- #

def test_the_repair_of_a_juxtaposed_atom_leaves_quoted_names_alone():
    legal = "fof(f1, axiom, (? [A] : (predicate2(A,enter,'John',string('(table C)'))))).\n"
    assert _repair_ape_tptp(legal) == (legal, 0)
    escaped = r"p('it\'s (table C)')"
    assert _repair_ape_tptp(escaped) == (escaped, 0)
    # the malformation itself, beside a quoted name that looks like it
    assert _repair_ape_tptp("((table C) & p('(man A)') & (dog B))") == \
        ("((table(C)) & p('(man A)') & (dog(B)))", 2)


def test_the_reified_cardinality_marker_has_six_arguments():
    # "There is an object." is the noun; "At least 3 men wait." keeps object/6
    noun = parse_tptp("fof(f1, axiom, (? [A] : (object(A)))).")[0].formula
    marker = parse_tptp(
        "fof(f1, axiom, (? [A,B] : (predicate1(A,wait,B) & object(B,man,countable,na,geq,3)))).")[0].formula
    assert _has_reified_object([noun]) is False
    assert _has_reified_object([marker]) is True
