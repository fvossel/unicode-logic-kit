"""A repair keeps what the text says: which arguments there are, how each symbol is spelled,
what kind of statement it is.

The expected texts are written down from the TPTP grammar: a comma inside an argument list
separates arguments, ``foo`` and ``'Foo'`` are two words, a clause is a flat disjunction of
literals with universal variables.
"""

import pytest

from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Function, Not, Or, Quantifier, Variable,
)
from unicode_logic_kit.fol.tptp_input import parse_tptp, parse_tptp_formula
from unicode_logic_kit.fol.tptp_repair import (
    _render, _render_clause, repair_tptp_formula, repair_tptp_problem,
)

X, Y = Variable("x"), Variable("y")


def kinds(result):
    return [issue.kind for issue in result.issues]


# ---------------------------------------------------------------------------
# Which name to quote
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, repaired", [
    # The comma separates two arguments; the second one's functor needs the quotes.
    ("q(X,Foo(Y))", "q(X,'Foo'(Y))"),
    # Nothing to quote inside part(...), whose two arguments are legal.
    ("part(X,f(Y)) & Foo(X)", "(part(X,f(Y)) & 'Foo'(X))"),
    ("r(a,1,g(Y)) => Bar(Y)", "(r(a,1,g(Y)) => 'Bar'(Y))"),
    # At the level of the formula no comma can separate anything: it is part of the name.
    ("1,2-diol(X) & part(X,f(X))", "('1,2-diol'(X) & part(X,f(X)))"),
    # The same with a space after the comma, and one level further down.
    ("part(X, Foo(Y))", "part(X,'Foo'(Y))"),
    ("p(f(X,Foo(Y)))", "p(f(X,'Foo'(Y)))"),
    # A stereodescriptor cannot start a term, so in an argument list it belongs to a name.
    ("p(X,(2S)Foo(Y))", "p(X,'(2S)Foo'(Y))"),
])
def test_a_comma_in_an_argument_list_separates_arguments(text, repaired):
    result = repair_tptp_formula(text)
    assert result.ok
    assert result.repaired_text == repaired
    assert parse_tptp_formula(result.repaired_text) == result.formula


@pytest.mark.parametrize("text, run", [
    # '1,2-diol' applied to X, or the two arguments 1 and '2-diol'(X)?
    ("p(1,2-diol(X))", "1,2-diol"),
    ("p(N,N-dimethyl(X))", "N,N-dimethyl"),
    # No reading without quotes at all: '1-a' is no term.
    ("p(1-a,2-diol(X))", "1-a,2-diol"),
])
def test_one_name_or_two_arguments_is_left_to_the_author(text, run):
    result = repair_tptp_formula(text)
    assert not result.ok
    assert result.repaired_text == text and not result.changed
    assert kinds(result) == ["syntax_error"]
    assert repr(run) in result.issues[0].message


@pytest.mark.parametrize("text, repaired", [
    # The short name is the end of the long one, in both orders.
    ("Acid(X) | carboxylicAcid(X)", "('Acid'(X) | carboxylicAcid(X))"),
    ("Acid(X) | CarboxylicAcid(X)", "('Acid'(X) | 'CarboxylicAcid'(X))"),
    ("CarboxylicAcid(X) | Acid(X)", "('CarboxylicAcid'(X) | 'Acid'(X))"),
    ("2b(a) & c2b(a)", "('2b'(a) & c2b(a))"),
    ("Foo_bar(a) & bar(a)", "('Foo_bar'(a) & bar(a))"),
    # Every occurrence of one name.
    ("Foo(a) & Foo(b)", "('Foo'(a) & 'Foo'(b))"),
    # The characters inside a quoted name and a comment are not a name to quote.
    ("Foo(a) & p('Foo(a)') /* Foo(b) */", "('Foo'(a) & p('Foo(a)'))"),
])
def test_a_name_is_quoted_where_it_stands_and_nowhere_else(text, repaired):
    result = repair_tptp_formula(text)
    assert result.ok
    assert result.repaired_text == repaired


# ---------------------------------------------------------------------------
# How a symbol is spelled
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text", [
    "foo('Foo')",              # the predicate is the bare foo, the constant the quoted 'Foo'
    "'Foo'(foo)",
    "foo(f('Foo'(a)))",        # 'Foo' is a function here
    "p('1-β-x')",              # a constant keeps its letters
    "'1-β-x'(a)",
    "p('α',alpha)",            # two constants
    "p('Acid')",
])
def test_a_formula_that_needs_nothing_comes_back_as_it_is(text):
    result = repair_tptp_formula(text)
    assert result.ok and not result.changed and result.issues == ()
    assert result.repaired_text == text
    assert parse_tptp_formula(result.repaired_text) == result.formula


@pytest.mark.parametrize("text", [
    "foo(a) & ~'Foo'(a)",      # satisfiable; written with one predicate it is not
    "Foo(a) & ~foo(a)",        # quoting Foo gives the pair above
    "Steroid(a) <=> steroid(a)",
    "'='(a,b) & p(a)",         # '=' in quotes is a predicate without a meaning
    "~'$true'",
])
def test_two_names_the_ast_cannot_keep_apart_are_a_collision(text):
    result = repair_tptp_formula(text)
    assert not result.ok and result.formula is None
    assert result.repaired_text == text
    assert kinds(result) == ["name_collision"]


def test_a_problem_keeps_the_two_spellings_of_its_statements():
    """foo(b) and 'Foo'(b) => q('Foo') do not prove q('Foo'), because foo is not 'Foo'.
    Every statement is canonical already, so the file comes back unchanged."""
    text = ("fof(a, axiom, foo(b)).\n"
            "fof(c, axiom, ('Foo'(b) => q('Foo'))).\n"
            "fof(g, conjecture, q('Foo')).\n")
    result = repair_tptp_problem(text)
    assert result.ok and not result.changed
    assert result.repaired_text == text


# ---------------------------------------------------------------------------
# What kind of statement it is
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("clause", [
    "p(X) | ~q(X) | r", "(p(X) | ~q(X) | r)", "~p(f(X,a))", "a = b | ~p(a)", "X != Y",
    "$false",
])
@pytest.mark.parametrize("close", [False, True])
def test_a_clause_is_canonical_as_a_flat_disjunction(clause, close):
    text = f"cnf(a, axiom, {clause})."
    result = repair_tptp_problem(text, close_free_variables=close)
    assert result.ok and not result.changed
    assert result.repaired_text == text
    assert result.entries[0].result.issues == ()      # its variables are not unbound


@pytest.mark.parametrize("clause, repaired", [
    ("(p(X) | (~(q(X)) | r))", "p(X) | ~q(X) | r"),    # brackets inside a clause go
    ("Foo(X) | p(X)", "'Foo'(X) | p(X)"),
])
def test_a_clause_is_repaired_as_a_clause(clause, repaired):
    result = repair_tptp_problem(f"cnf(a, axiom, {clause}).")
    assert result.ok and result.changed
    assert result.repaired_text == f"cnf(a, axiom, {repaired})."


def test_the_formula_of_a_clause_is_what_the_statement_says():
    text = "cnf(a, axiom, p(X) | ~q(Y))."
    [entry] = repair_tptp_problem(text).entries
    expected = Quantifier("∀", X, Quantifier("∀", Y, Or(Atom("P", [X]), Not(Atom("Q", [Y])))))
    assert entry.result.formula == expected == parse_tptp(text)[0].formula


@pytest.mark.parametrize("formula", ["p & q", "p => q", "![X]: p(X)", "~(p | q)"])
def test_what_is_no_clause_is_reported(formula):
    text = f"cnf(a, axiom, {formula})."
    result = repair_tptp_problem(text)
    assert not result.ok
    assert result.repaired_text == text
    assert "disjunction of literals" in result.entries[0].result.issues[0].message


@pytest.mark.parametrize("typed", ["![X: human]: p(X)", "![X: $int]: p(X)", "?[X: $i, Y: s]: r(X,Y)"])
def test_a_refusal_of_the_reader_or_the_writer_is_a_result(typed):
    result = repair_tptp_formula(typed)
    assert not result.ok and result.formula is None
    assert kinds(result) == ["syntax_error"]
    # One such statement does not block the other.
    problem = repair_tptp_problem(
        f"fof(bad, axiom, {typed}).\nfof(good, axiom, p <=> q & r).\n")
    assert [e.result.ok for e in problem.entries] == [False, True]
    assert "fof(good, axiom, (p <=> (q & r)))." in problem.repaired_text


def test_a_quoted_statement_name_is_located_and_kept():
    text = "fof('ax-1, (a)', axiom, p <=> q & r).\n"
    result = repair_tptp_problem(text)
    assert [e.name for e in result.entries] == ["ax-1, (a)"]
    assert result.repaired_text == "fof('ax-1, (a)', axiom, (p <=> (q & r))).\n"


def test_the_ast_of_a_repaired_name_is_the_one_of_the_quoted_text():
    result = repair_tptp_formula("part(X,f(Y)) & Foo(X)")
    assert result.formula == And(
        Atom("Part", [X, Function("f", [Y])]), Atom("Foo", [X]))
    assert repair_tptp_formula("p('α')").formula == Atom("P", [Constant("α")])


# ---------------------------------------------------------------------------
# The word of an arithmetic symbol
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, repaired", [
    # The minus of one argument is $uminus, the one of two $difference.
    ("p($uminus(X)) & q", "(p($uminus(X)) & q)"),
    ("p($difference(X,$uminus(1))) & q", "(p($difference(X,$uminus(1))) & q)"),
    ("$less($uminus(X),X) | q", "($less($uminus(X),X) | q)"),
    ("$uminus(X) != Y", "($uminus(X) != Y)"),
])
def test_a_repair_keeps_the_word_and_its_number_of_arguments(text, repaired):
    result = repair_tptp_formula(text)
    assert result.ok and result.repaired_text == repaired
    assert parse_tptp_formula(repaired) == result.formula == parse_tptp_formula(text)


@pytest.mark.parametrize("node, word", [
    (Atom("P", [Function("+", [X, X, X])]), r"\$sum"),
    (Atom("P", [Function("*", [X])]), r"\$product"),
    (Atom("<", [X]), r"\$less"),
    (Atom("=", [X, X, X]), "="),
    (Not(Atom("≥", [X, X, X])), r"\$greatereq"),
])
def test_the_writer_has_no_word_for_another_number_of_arguments(node, word):
    """Quoted, the symbol would be an ordinary name of the text, which says something else."""
    for write in (_render, _render_clause):
        with pytest.raises(NotImplementedError, match=word):
            write(node, {})


@pytest.mark.parametrize("text", ["$less(X) & q", "p($sum(X,X,X))", "p($difference(X))"])
def test_a_text_with_a_word_at_another_number_is_no_success(text):
    result = repair_tptp_formula(text)
    assert not result.ok and result.repaired_text == text and kinds(result) == ["syntax_error"]
