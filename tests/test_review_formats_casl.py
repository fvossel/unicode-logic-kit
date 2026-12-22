"""CASL names are CASL words, and a sort is everything only when the spec says so.

Expected values come from the two languages: a CASL word is groups of letters, digits and
primes joined by single underscores (``__`` marks an argument place), and a sort of the kit
is a part of the universe, so a quantifier over it may drop the sort only when no element of
the spec can lie outside it.
"""

import pytest

from unicode_logic_kit import is_valid
from unicode_logic_kit.fol.casl_export import CASL_KEYWORDS, HETS_KEYWORDS, to_casl_spec
from unicode_logic_kit.fol.casl_import import CaslImportError, parse_casl_spec
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Function, Implies, Quantifier, SortedQuantifier, Variable,
)

X, Y = Variable("x"), Variable("y")


def over(sort, body, variable=X):
    return SortedQuantifier("∀", variable, sort, body)


def every(body, variable=X):
    return Quantifier("∀", variable, body)


# ---------------------------------------------------------------------------
# Names
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("word", sorted(HETS_KEYWORDS - CASL_KEYWORDS))
def test_a_word_only_hets_reserves_is_a_name_for_the_reader_and_none_for_the_writer(word):
    a = Constant("a")
    for formula in (Atom("P", [Constant(word)]), Atom(word, [a]), Atom("P", [Function(word, [a])]),
                    over(word, Atom("P", [X]))):
        with pytest.raises(ValueError, match="reserved"):
            to_casl_spec([formula])
    text = f"spec T =\n  sort s\n  op {word} : s\n  pred P : s\n  . P({word})\nend\n"
    assert parse_casl_spec(text).axioms == (Atom("P", [Constant(word)]),)


def test_a_name_the_dol_writer_mints_is_no_reserved_word():
    # _of is no CASL word; its groups give "of", which HETS reserves.
    from unicode_logic_kit.hets.dol import sanitize_modal_identifiers
    assert sanitize_modal_identifiers(Atom("P", [Constant("_of")])) == Atom("P", [Constant("of_2")])


@pytest.mark.hets_live
def test_hets_reads_none_of_the_reserved_words_as_a_name():
    from unicode_logic_kit.hets import HetsClient, discover_hets_url, hets_available
    if not hets_available():
        pytest.skip("no reachable HETS server")
    client = HetsClient(discover_hets_url(start_container=False)[0])

    def reads(word):
        try:
            client.dg(client.upload(f"spec T =\n  sort s\n  op {word} : s\nend\n", "w.casl"))
            return True
        except RuntimeError:
            return False
    assert reads("cat")
    assert [w for w in sorted(HETS_KEYWORDS - CASL_KEYWORDS) if reads(w)] == []


@pytest.mark.parametrize("name", ["a__b", "Part_", "Http___ex_org_Thing", "x_"])
def test_a_name_that_is_no_casl_word_is_refused(name):
    everywhere = [
        Atom("P", [Constant(name)]),
        Atom(name, [Constant("a")]),
        Atom("P", [Function(name, [Constant("a")])]),
        over(name, Atom("P", [X])),
    ]
    for formula in everywhere:
        with pytest.raises(ValueError, match="not a simple CASL identifier"):
            to_casl_spec([formula])
    with pytest.raises(ValueError, match="not a simple CASL identifier"):
        to_casl_spec([Atom("P", [Constant("a")])], spec_name=name)


@pytest.mark.parametrize("name", ["a_b", "a_b_c1", "Part", "a1_2b", "x'"])
def test_a_casl_word_is_written_and_read_back(name):
    formula = Atom("P", [Constant(name)])
    assert parse_casl_spec(to_casl_spec([formula])).axioms == (formula,)


@pytest.mark.parametrize("text", [
    "spec S = sort Thing ops a__b : Thing preds P : Thing . P(a__b) end",
    "spec S = sort Part_ end",
    "spec S = sort Thing preds __ < __ : Thing * Thing end",
])
def test_the_reader_names_the_place_marker(text):
    with pytest.raises(CaslImportError, match="'__' marks the place of an argument"):
        parse_casl_spec(text)


# ---------------------------------------------------------------------------
# The default sort
# ---------------------------------------------------------------------------

def spec(sorts, default_sort="Thing"):
    return parse_casl_spec(
        f"spec S = {sorts} ops e : Entity preds P : Thing "
        ". forall x : Thing . P(x) end", default_sort=default_sort)


@pytest.mark.parametrize("sorts", [
    "sort Thing < Entity",                      # e is an Entity and need not be a Thing
    "sorts Thing, Entity",                      # nor when the sorts are unrelated
    "sort Thing < Middle sort Middle < Entity",
    "sort Item < Thing sort Entity",            # one sort below, another beside it
])
def test_the_default_sort_is_kept_when_something_can_lie_outside_it(sorts):
    [axiom] = spec(sorts).axioms
    assert axiom == over("Thing", Atom("P", [X]))
    # So the axiom says nothing about an element that is no Thing.
    assert not is_valid(Implies(axiom, Atom("P", [Constant("e")])))


@pytest.mark.parametrize("sorts", [
    "sort Entity < Thing",
    "sort Entity < Middle sort Middle < Thing",
    "sort Entity, Other < Thing",
])
def test_the_default_sort_is_everything_when_every_sort_lies_below_it(sorts):
    [axiom] = spec(sorts).axioms
    assert axiom == every(Atom("P", [X]))
    assert is_valid(Implies(axiom, Atom("P", [Constant("e")])))


def test_the_top_sort_can_be_named_as_the_default_one():
    parsed = parse_casl_spec(
        "spec S = sort Thing < Entity preds P : Entity; Q : Thing "
        ". forall x : Entity . P(x) . forall x : Thing . Q(x) end", default_sort="Entity")
    assert parsed.axioms == (every(Atom("P", [X])), over("Thing", Atom("Q", [X])))


def test_two_things_beside_the_default_sort_stay_two():
    """Thing has one element (everything in it is c); a and b are Persons, of whom the spec
    does not say that they are one. Read without the sort, a = b would follow."""
    parsed = parse_casl_spec(
        "spec S = sorts Thing, Person ops c : Thing; a : Person; b : Person "
        ". forall x : Thing . x = c . a = b %implied end")
    [axiom], [conjecture] = parsed.axioms, parsed.conjectures
    assert not is_valid(Implies(axiom, conjecture))


def test_an_unsorted_quantifier_next_to_a_sort_reads_back_as_the_text_says_it():
    """The export gives the unsorted quantifier a sort of its own, Thing, beside Person."""
    formulas = [every(Atom("P", [X])), over("Person", Atom("Q", [Y]), Y)]
    parsed = parse_casl_spec(to_casl_spec(formulas))
    assert parsed.axioms == (over("Thing", Atom("P", [X])), formulas[1])


def test_the_sort_is_dropped_at_every_depth():
    formula = every(And(Atom("P", [X]), Quantifier("∃", Y, Atom("R", [X, Y]))))
    assert parse_casl_spec(to_casl_spec([formula])).axioms == (formula,)
