"""A normal form is stable under its own pass, and Horn is a property of clauses as sets."""

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.atp.resolution import to_clauses
from unicode_logic_kit.fol.normalforms import is_horn, skolemize, to_cnf, to_dnf, to_pnf
from unicode_logic_kit.fol.nodes import Quantifier, free_variables

plain, sorted_logic = MSFLParser().parse, MSFLParser(many_sorted=True).parse


def parse(text):
    """The formula of ``text``; ``:`` writes a sort."""
    return (sorted_logic if ":" in text and "|" not in text else plain)(text)


FORMULAS = [
    "∀x P(x)",
    "∀x ∃y (P(x) ∨ (Q(y) ∧ R(x, y)))",
    "∃x P(x) → ∀x (P(x) ∧ ∃x Q(x))",
    "¬(∀x P(x) ↔ ∃y Q(y))",
    "∀v1 (P(v1) ∨ ∃v0 R(v0, v1))",        # the names of the prefix, in the wrong order
    "∀v0 R(v0, v1)",                      # v1 is free
    "∃x ∀y R(x, y) ⊕ P(v0)",
    "∀x:Human (P(x) → ∃y:Dog R(x, y))",
]


@pytest.mark.parametrize("normal_form", [to_pnf, to_cnf, to_dnf])
@pytest.mark.parametrize("text", FORMULAS)
def test_a_normal_form_is_its_own_normal_form(normal_form, text):
    once = normal_form(parse(text))
    assert normal_form(once) == once


@pytest.mark.parametrize("text, expected", [
    ("∀x P(x)", "∀v0 P(v0)"),
    ("∀v0 P(v0)", "∀v0 P(v0)"),
    ("∀v1 ∃v0 R(v0, v1)", "∀v0 ∃v1 R(v1, v0)"),        # numbered in the order of the prefix
    ("∀v0 R(v0, v1)", "∀v0 R(v0, v1)"),                # v1 is free and v0 is not
    ("∀v1 R(v0, v1)", "∀v1 R(v0, v1)"),                # v0 is free, so the first name is v1
    ("∀x (P(x) ∧ ∃x Q(x))", "∀v0 ∃v1 (P(v0) ∧ Q(v1))"),
])
def test_the_bound_names_do_not_depend_on_the_old_ones(text, expected):
    result = to_pnf(parse(text))
    assert result == parse(expected)
    assert free_variables(result) == free_variables(parse(text))


def test_a_cardinality_term_keeps_its_own_binder():
    """The binder of |{v0 : …}| is no quantifier of the prefix and keeps its name, so the
    prefix must not take v0: ∀x becomes ∀v1."""
    result = to_pnf(parse("∀x (|{v0 : R(v0, x)}| > 2)"))
    assert result == parse("∀v1 (|{v0 : R(v0, v1)}| > 2)")


def test_skolem_terms_still_take_the_universals_before_them():
    assert skolemize(parse("∀y ∃x R(x, y)")).to_unicode_str() == "∀v0 R(sk0(v0), v0)"


# ---------------------------------------------------------------------------
# Horn
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, horn, clauses", [
    # clauses: how many the clausal form has, counted by hand
    ("P ∨ ⊥", True, 1),               # {P}
    ("P → Q ∨ ⊥", True, 1),           # {¬P, Q}
    ("⊤ ∨ P", True, 0),               # true
    ("P → ⊤", True, 0),
    ("P → ⊥", True, 1),               # {¬P}
    ("¬P → P", True, 1),              # {P}
    ("P ∨ P", True, 1),
    ("∀x (P(x) ∨ P(x) ∨ ⊥)", True, 1),
    ("(P ∨ ¬⊤) ∧ (P → Q)", True, 2),
    ("P ∨ Q", False, 1),
    ("P ∨ Q ∨ ⊥", False, 1),
    ("∀x (P(x) ∨ P(a))", False, 1),   # two literals: P of every x, and P of a
    ("P ∨ ¬P ∨ Q", False, 1),         # {P, ¬P, Q}: the form counts, not the meaning
])
def test_horn_counts_the_positive_literals_of_a_clause_as_a_set(text, horn, clauses):
    formula = parse(text)
    assert is_horn(formula) is horn
    assert len(to_clauses(formula)) == clauses


def test_the_output_has_as_many_quantifiers_as_the_input():
    """¬(∀x P(x) ↔ ∃y Q(y)): each side occurs twice in the expansion, so four quantifiers."""
    result = to_cnf(parse("¬(∀x P(x) ↔ ∃y Q(y))"))
    names = [n.variable.name for n in result.walk() if isinstance(n, Quantifier)]
    assert names == ["v0", "v1", "v2", "v3"]
