"""One model, read alike by every clause of the possible-worlds evaluators.

* A comparison with a cardinality term counts the individuals of the world, as the counting
  quantifiers do.
* A model update (an announcement, a product with an action model) carries every component over
  that it does not change, the nominals too.
* An individual is any hashable value and is named by its text in the keys of a valuation.
* Two different atoms with one key are refused by every evaluator that reads a keyed valuation.
* DOT goes to Graphviz as UTF-8.
"""

import subprocess
import sys

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import (
    And, Atom, Cardinality, Constant, Implies, LukImplication, Not, Number, Or, Quantifier,
    Variable)
from unicode_logic_kit.semantics.action_models import (
    ActionModel, product_update, public_announcement_action)
from unicode_logic_kit.semantics.dynamic_epistemic import announce
from unicode_logic_kit.semantics.fuzzy_kripke import FuzzyKripkeModel, satisfies_fuzzy_modal
from unicode_logic_kit.semantics.intuitionistic import (
    IntKripkeModel, int_countermodel, int_valid)
from unicode_logic_kit.semantics.kripke import (
    KripkeModel, ctl_af, ctl_au, ctl_eg, ctl_ex, satisfies_modal)

MODAL = MSFLParser(modal=True)
parse = MODAL.parse


# ---------------------------------------------------------------------------
# Counting at a world
# ---------------------------------------------------------------------------

# World 0 holds two individuals of three that are P (a and b), world 1 none of its one individual.
COUNTING = KripkeModel(
    {0, 1}, {"alethic": {(0, 1)}, "temporal": {(0, 1), (1, 1)}},
    {0: {"P(a)", "P(b)", "Q(a)"}, 1: {"Q(c)"}},
    domains={0: {"a", "b", "c"}, 1: {"c"}})


@pytest.mark.parametrize("text, world, expected", [
    # |P| is 2 at world 0 and 0 at world 1; |Q| is 1 at both
    ("|{x : P(x)}| ≥ 0", 0, True),
    ("|{x : P(x)}| ≥ 0", 1, True),
    ("|{x : P(x)}| ≥ 2", 0, True),
    ("|{x : P(x)}| ≥ 3", 0, False),
    ("|{x : P(x)}| > 1", 0, True),
    ("|{x : P(x)}| < 1", 1, True),
    ("|{x : P(x)}| ≤ 1", 0, False),
    ("|{x : P(x)}| = 2", 0, True),
    ("|{x : P(x)}| = 2", 1, False),
    ("|{x : P(x)}| ≠ 2", 1, True),
    ("3 > |{x : P(x)}|", 0, True),
    ("|{x : P(x)}| > |{x : Q(x)}|", 0, True),
    ("|{x : P(x)}| > |{x : Q(x)}|", 1, False),
    ("|{x : Q(x)}| = |{y : Q(y)}|", 1, True),
    ("□(|{x : P(x)}| = 0)", 0, True),
    ("□(|{x : P(x)}| ≥ 1)", 0, False),
    ("∀y (Q(y) → |{x : P(x) ∧ Q(y)}| = 2)", 0, True),     # Q(a) only, then |P| = 2
])
def test_a_cardinality_comparison_counts_the_individuals_of_the_world(text, world, expected):
    assert satisfies_modal(parse(text), COUNTING, world) is expected


@pytest.mark.parametrize("op, symbol", [("ge", "≥"), ("le", "≤"), ("eq", "=")])
@pytest.mark.parametrize("bound", [0, 1, 2, 3])
@pytest.mark.parametrize("world, size", [(0, 2), (1, 0)])
def test_a_cardinality_comparison_agrees_with_the_counting_quantifier(
        op, symbol, bound, world, size):
    expected = {"ge": size >= bound, "le": size <= bound, "eq": size == bound}[op]
    assert satisfies_modal(parse(f"|{{x : P(x)}}| {symbol} {bound}"), COUNTING, world) is expected
    assert satisfies_modal(parse(f"∃{symbol}{bound} x P(x)"), COUNTING, world) is expected


def test_the_branching_time_functions_count_too():
    none, two = parse("|{x : P(x)}| = 0"), parse("|{x : P(x)}| = 2")
    # the only path from 0 is 0, 1, 1, ...: |P| is 2, then 0 for ever
    assert ctl_ex(COUNTING, 0, none) is True
    assert ctl_af(COUNTING, 0, none) is True
    assert ctl_eg(COUNTING, 0, none) is False
    assert ctl_eg(COUNTING, 1, none) is True
    assert ctl_au(COUNTING, 0, two, none) is True
    assert ctl_au(COUNTING, 0, none, two) is True       # |P| = 2 already holds at 0
    assert ctl_au(COUNTING, 1, none, two) is False


CARDINALITY = Cardinality(Variable("x"), Atom("P", [Variable("x")]))


@pytest.mark.parametrize("atom", [
    Atom("Even", [CARDINALITY]),                        # a number is no individual
    Atom("=", [CARDINALITY, Constant("a")]),
    Atom("=", [Constant("a"), Constant("a")]),
])
def test_an_atom_that_needs_a_reading_of_terms_is_refused_wherever_it_stands(atom):
    # P(a) is true at world 0, so the disjunction would never look at its second part
    formula = Or(Atom("P", [Constant("a")]), atom)
    with pytest.raises(NotImplementedError):
        satisfies_modal(formula, COUNTING, 0)
    with pytest.raises(NotImplementedError):
        ctl_ex(KripkeModel({0}), 0, atom)               # no successor to evaluate it at


# ---------------------------------------------------------------------------
# A model update keeps what it does not change
# ---------------------------------------------------------------------------

def two_worlds(true_at, **nominals):
    return KripkeModel({0, 1}, {"alethic": {(0, 1)}, "K:a": {(0, 0), (0, 1), (1, 1)}},
                       {w: {"P"} for w in true_at}, nominals=nominals)


@pytest.mark.parametrize("text", ["[P!]@i P", "⟨P!⟩@i P", "↓x.[P!]x", "↓x.⟨P!⟩x", "[P!][P!]@i P"])
def test_an_announcement_that_deletes_no_world_changes_nothing(text):
    # P is true at both worlds, so the announced model is the model
    assert satisfies_modal(parse(text), two_worlds({0, 1}, i=0), 0) is True


def test_a_surviving_nominal_names_its_world_after_the_announcement():
    # P holds at world 1 only: j names it before and after
    model = two_worlds({1}, i=0, j=1)
    assert announce(model, parse("P")).nominals == {"j": 1}
    assert satisfies_modal(parse("[P!]@j P"), model, 1) is True


@pytest.mark.parametrize("text", ["[P!]@i P", "[P!][P!]@i P", "[P!]i"])
def test_a_nominal_of_a_deleted_world_is_refused_with_the_reason(text):
    with pytest.raises(ValueError, match="deleted by an announcement"):
        satisfies_modal(parse(text), two_worlds({1}, i=0), 1)


def test_a_nominal_the_model_never_had_is_refused_as_before():
    with pytest.raises(ValueError, match="has no world assignment in this model"):
        satisfies_modal(parse("[P!]@k P"), two_worlds({0, 1}, i=0), 0)


def test_the_product_with_a_public_announcement_agrees_with_the_announcement_on_nominals():
    model = two_worlds({1}, i=0, j=1)
    product = product_update(
        KripkeModel(model.worlds, {"K:a": model.relation("K:a")}, model.valuation,
                    nominals=model.nominals),
        public_announcement_action(parse("P"), ["a"]))
    assert product.nominals == {"j": (1, "!")}
    assert satisfies_modal(parse("@j P"), product, (1, "!")) is True
    with pytest.raises(ValueError, match="0 copies"):
        satisfies_modal(parse("@i P"), product, (1, "!"))


def test_a_world_that_two_events_copy_is_named_by_no_nominal_of_the_product():
    true = parse("P ∨ ¬P")
    action = ActionModel(["e", "f"], {"e": true, "f": parse("P")},
                         {"K:a": {("e", "e"), ("f", "f")}})
    # world 1 has the copies (1, e) and (1, f), world 0 only (0, e)
    product = product_update(KripkeModel({0, 1}, {"K:a": {(0, 1)}}, {1: {"P"}},
                                         nominals={"i": 0, "j": 1}), action)
    assert product.nominals == {"i": (0, "e")}
    with pytest.raises(ValueError, match="2 copies"):
        satisfies_modal(parse("@j P"), product, (0, "e"))


# ---------------------------------------------------------------------------
# Individuals that are no strings
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("individual, key", [(7, "P(7)"), ("7", "P(7)"), ((1, 2), "P((1, 2))"),
                                             (frozenset(), "P(frozenset())")])
@pytest.mark.parametrize("text, expected", [
    ("∀x P(x)", True), ("∃x P(x)", True), ("∃x ¬P(x)", False)])
def test_an_individual_is_named_by_its_text(individual, key, text, expected):
    # P holds of the one individual there is
    formula = MSFLParser().parse(text)
    assert satisfies_modal(formula, KripkeModel({0}, valuation={0: {key}},
                                                domain=[individual]), 0) is expected
    assert IntKripkeModel({0: frozenset({0})}, {key: frozenset({0})},
                          {0: frozenset({individual})}).forces(0, formula) is expected


def test_counting_and_predicate_quantifiers_name_individuals_the_same_way():
    model = KripkeModel({0}, valuation={0: {"P(1)", "P(2)"}}, domain=[1, 2, 3])
    assert satisfies_modal(parse("∃=2 x P(x)"), model, 0) is True
    assert satisfies_modal(parse("|{x : P(x)}| = 2"), model, 0) is True
    second_order = MSFLParser(modal=True, second_order=True)
    # some property holds of exactly the individuals P does not hold of: of 3 alone
    assert satisfies_modal(second_order.parse("∃R (∀x (R(x) ↔ ¬P(x)) ∧ ∃=1 x R(x))"),
                           model, 0) is True


def test_a_numeral_in_a_formula_names_the_number_in_the_domain():
    model = KripkeModel({0}, valuation={0: {"P(7)"}}, domain=[7, 8])
    assert satisfies_modal(parse("P(7) ∧ ∃x ¬P(x)"), model, 0) is True


@pytest.mark.parametrize("domain", [[7], ["7"]])
@pytest.mark.parametrize("term, name", [(Number(7), "7"), (Constant("7"), "7"),
                                        (Variable("y"), "y")])
def test_an_individual_is_the_one_a_term_of_its_name_speaks_about(domain, term, name):
    # P holds of the individual named by the term and of no other: so everything is P if that is
    # the only individual, and not with a second one
    x = Variable("x")
    formula = Implies(Atom("P", [term]), Quantifier("∀", x, Atom("P", [x])))
    only = domain if name == "7" else [name]
    for individuals, expected in ((only, True), ([*only, "b"], False)):
        model = KripkeModel({0}, valuation={0: {f"P({name})"}}, domain=individuals)
        assert satisfies_modal(formula, model, 0) is expected
        forced = IntKripkeModel({0: frozenset({0})}, {f"P({name})": frozenset({0})},
                                {0: frozenset(individuals)}).forces(0, formula)
        assert forced is expected


@pytest.mark.parametrize("text", ["P(7) → ∀x P(x)", "P(y) → ∃x Q(x)", "∃x P(x) → P(y)"])
def test_the_intuitionistic_countermodel_evaluates_to_what_was_searched(text):
    # each formula fails in a one-world model with a second individual
    formula = MSFLParser().parse(text)
    model, world = int_countermodel(formula)
    assert model.forces(world, formula) is False


def test_a_free_variable_is_not_captured_by_a_binder_of_its_name():
    # Q(y) ∧ ∃x ∀y R(x, y) with R the identity on the individuals "y" and "z". No individual is
    # related to both, so the second conjunct is false. The instance of x by the parameter y
    # would read ∀y R(y, y), which is true, if the binder captured it.
    y = Variable("y")
    formula = And(Atom("Q", [y]),
                  Quantifier("∃", Variable("x"),
                             Quantifier("∀", y, Atom("R", [Variable("x"), y]))))
    model = KripkeModel({0}, valuation={0: {"Q(y)", "R(y, y)", "R(z, z)"}}, domain=["y", "z"])
    assert satisfies_modal(formula, model, 0) is False


@pytest.mark.parametrize("domain", [[7, "7"], [(1, 2), "(1, 2)"]])
def test_two_individuals_of_one_name_are_refused(domain):
    with pytest.raises(ValueError, match="are both named"):
        KripkeModel({0}, domain=domain)
    with pytest.raises(ValueError, match="are both named"):
        IntKripkeModel({0: frozenset({0})}, {}, {0: frozenset(domain)})


# ---------------------------------------------------------------------------
# One key, one atom
# ---------------------------------------------------------------------------

NUMERAL, NAMED = Atom("P", [Number(1)]), Atom("P", [Constant("1")])
TWO_PLACES = Atom("P", [Constant("a"), Constant("a")])
ONE_PLACE = Atom("P", [Constant("a, a")])
PAIRS = [(NUMERAL, NAMED), (TWO_PLACES, ONE_PLACE),
         (Atom("P", [Variable("x")]), Atom("P", [Constant("x")]))]


@pytest.mark.parametrize("first, second", PAIRS)
@pytest.mark.parametrize("connective", [Implies, Or, And])
def test_every_evaluator_refuses_two_atoms_with_one_key(first, second, connective):
    # with an empty valuation both atoms are false, so a short-circuit never reaches the second
    # atom of the implication or the conjunction: the pair is refused all the same
    formula = connective(first, second)
    with pytest.raises(NotImplementedError, match="two different atoms have one key"):
        satisfies_modal(formula, KripkeModel({0}), 0)
    with pytest.raises(NotImplementedError, match="two different atoms have one key"):
        IntKripkeModel({0: frozenset({0})}, {}).forces(0, formula)
    with pytest.raises(NotImplementedError, match="two different atoms have one key"):
        satisfies_fuzzy_modal(LukImplication(first, second), FuzzyKripkeModel({0}), 0)


def test_a_bound_variable_and_a_constant_of_its_name_are_no_such_pair():
    # P('x') is false of the constant x, and ∀x P(x) speaks about the individual a
    x = Variable("x")
    formula = And(Quantifier("∀", x, Atom("P", [x])), Not(Atom("P", [Constant("x")])))
    assert satisfies_modal(formula, KripkeModel({0}, valuation={0: {"P(a)"}}, domain=["a"]), 0)
    assert IntKripkeModel({0: frozenset({0})}, {"P(a)": frozenset({0})},
                          {0: frozenset({"a"})}).forces(0, formula)


def test_the_first_order_intuitionistic_search_does_not_merge_two_atoms():
    # One world, P/1 true of the element "a, a", P/2 and Q empty: the antecedent is forced and
    # the conclusion is not, so the formula is not valid. The two ground atoms print alike.
    x = Variable("x")
    no_q = Quantifier("∃", x, Atom("Q", [x]))
    formula = Implies(And(Not(TWO_PLACES), ONE_PLACE), no_q)
    with pytest.raises(NotImplementedError, match="two different atoms have one key"):
        int_valid(formula)
    renamed = Implies(And(Not(TWO_PLACES), Atom("P", [Constant("c")])), no_q)
    assert int_valid(renamed) is False


@pytest.mark.parametrize("bounds", [{"max_worlds": 0}, {"domain_elements": 0}])
def test_a_search_over_no_model_is_no_proof(bounds):
    # ∀x P(x) is false in the one-world model whose individual is no P
    formula = MSFLParser().parse("∀x P(x)")
    assert int_valid(formula) is False
    with pytest.raises(ValueError, match="no model to search"):
        int_countermodel(formula, **bounds)


# ---------------------------------------------------------------------------
# The picture of a model
# ---------------------------------------------------------------------------

def test_the_dot_text_reaches_graphviz_as_utf_8(monkeypatch):
    # An interpreter stands in for ``dot``: it answers with the bytes it was given. A call that
    # names no encoding gets the one of a machine with a Western code page, which has no
    # character for ≤ or ₀.
    echo = [sys.executable, "-c",
            "import sys; sys.stdout.buffer.write(sys.stdin.buffer.read())"]
    run = subprocess.run
    from unicode_logic_kit.semantics import kripke as module
    monkeypatch.setattr(module.shutil, "which", lambda name: "dot")
    monkeypatch.setattr(module.subprocess, "run", lambda command, **options: run(
        echo, **{"encoding": "cp1252", **options}))
    model = KripkeModel({"w₀"}, valuation={"w₀": {"x ≤ y"}})
    assert model.to_svg() == model.to_dot()
    assert "x ≤ y" in model._repr_svg_() and "w₀" in model._repr_svg_()
