"""What a TPTP or QMLTP text says is what the reader returns.

Four things a text says without a word of its own, or with one the kit spells differently:
the variables of a clause are universal; two symbols are two symbols, also when the kit's
spelling folds them together; a quoted name has no meaning; a statement name may be shared.
Each expected formula is worked out from the TPTP reading of the text, in the comments.
"""

import pytest

from unicode_logic_kit import is_satisfiable, is_valid
from unicode_logic_kit.fol._source_symbols import SourceSymbols
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Function, Implies, Not, Number, Or, Quantifier, Variable,
)
from unicode_logic_kit.fol.qmltp_input import (
    QmltpParsingError, parse_qmltp, parse_qmltp_formula,
)
from unicode_logic_kit.fol.tptp_input import (
    TptpParsingError, parse_tff_problem, parse_tptp, parse_tptp_formula,
)

X, Y = Variable("x"), Variable("y")
A, B, C = Constant("a"), Constant("b"), Constant("c")


# ---------------------------------------------------------------------------
# The variables of a clause are universal
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("clause, expected", [
    # One variable.
    ("p(X)", Quantifier("∀", X, Atom("P", [X]))),
    # Two, in the order they first occur: Y before X.
    ("p(Y) | q(X,Y)", Quantifier("∀", Y, Quantifier("∀", X, Or(
        Atom("P", [Y]), Atom("Q", [X, Y]))))),
    # A variable inside a function term is a variable of the clause too.
    ("~p(f(X))", Quantifier("∀", X, Not(Atom("P", [Function("f", [X])])))),
    # A ground clause has nothing to close.
    ("p(a) | ~q(b)", Or(Atom("P", [A]), Not(Atom("Q", [B])))),
])
def test_a_cnf_statement_is_the_universal_closure_of_its_literals(clause, expected):
    [record] = parse_tptp(f"cnf(c, axiom, {clause}).")
    assert record.formula == expected


def test_a_clause_set_without_a_model_is_unsatisfiable():
    """p(X) holds of everything, so of c, and ~p(c) denies it: the instance X = c is the
    contradiction. With x free the two clauses would have a model (x another element)."""
    clause, denied = parse_tptp("cnf(a, axiom, p(X)). cnf(g, negated_conjecture, ~p(c)).")
    assert not is_satisfiable(And(clause.formula, denied.formula))
    assert is_valid(Implies(clause.formula, Atom("P", [C])))


def test_only_a_cnf_statement_closes_its_variables():
    """A fof statement and a bare formula say nothing about a free variable."""
    assert parse_tptp("fof(a, axiom, p(X)).")[0].formula == Atom("P", [X])
    assert parse_tptp_formula("p(X)") == Atom("P", [X])


# ---------------------------------------------------------------------------
# Two symbols of the text are two symbols of the kit, or the text is refused
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text", [
    "foo(a) & ~'Foo'(a)",                  # predicates
    "'P'(a) => p(a)",
    "foo & ~'Foo'",                        # propositions
    "foo(a) | 'Foo'",                      # the kit would read both as Foo
    "![X: human]: ?[Y: 'Human']: r(X,Y)",  # sorts
    "![X: human]: 'Human'(X)",             # a sort is the predicate of its name
])
def test_two_symbols_that_capitalising_would_merge_are_refused(text):
    with pytest.raises(TptpParsingError, match="differ only by the case of the first letter"):
        parse_tptp_formula(text)


@pytest.mark.parametrize("text, expected", [
    # 'foo' and foo are one TPTP word.
    ("foo(a) & ~'foo'(a)", And(Atom("Foo", [A]), Not(Atom("Foo", [A])))),
    # Constants and functions keep their case, so these four stay four symbols.
    ("p('A',a)", Atom("P", [Constant("A"), A])),
    ("p('F'(a),f(a))", Atom("P", [Function("F", [A]), Function("f", [A])])),
    # A predicate and a function of one name are told apart by their place.
    ("p('P'(a))", Atom("P", [Function("P", [A])])),
    # 'Foo' alone meets nothing.
    ("'Foo'(a)", Atom("Foo", [A])),
])
def test_what_the_kit_keeps_apart_is_read(text, expected):
    assert parse_tptp_formula(text) == expected


def test_the_whole_problem_is_one_text(tmp_path):
    """The two spellings stand in different statements, and in different files."""
    with pytest.raises(TptpParsingError, match="'foo'.*'Foo'"):
        parse_tptp("fof(a, axiom, foo(a)). fof(b, axiom, ~'Foo'(a)).")
    (tmp_path / "more.ax").write_text("fof(b, axiom, ~'Foo'(a)).\n", encoding="utf-8")
    with pytest.raises(TptpParsingError, match="'foo'.*'Foo'"):
        parse_tptp("fof(a, axiom, foo(a)). include('more.ax').", base_dir=str(tmp_path))


def test_formulas_read_one_by_one_can_share_the_record_of_their_text():
    symbols = SourceSymbols("TPTP", TptpParsingError)
    assert parse_tptp_formula("foo(a)", symbols=symbols) == Atom("Foo", [A])
    with pytest.raises(TptpParsingError, match="'foo'.*'Foo'"):
        parse_tptp_formula("~'Foo'(a)", symbols=symbols)
    # Without the record each call is a text of its own.
    assert parse_tptp_formula("~'Foo'(a)") == Not(Atom("Foo", [A]))


@pytest.mark.parametrize("declarations", [
    "tff(s, type, 'Human': $tType). tff(t, type, human: $tType).",
    "tff(p, type, foo: $i > $o). tff(q, type, 'Foo': $i > $o).",
    "tff(p, type, foo: $o). tff(q, type, 'Foo': $o).",
])
def test_declared_symbols_are_compared_like_used_ones(declarations):
    with pytest.raises(TptpParsingError, match="differ only by the case of the first letter"):
        parse_tff_problem(declarations + " tff(a, axiom, r(a)).")


# ---------------------------------------------------------------------------
# A quoted name is a symbol without a meaning
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, name", [
    ("~'='(a,a)", "="),            # satisfiable in TPTP: '=' is any binary predicate
    ("'<'(a,b) & ~$less(a,b)", "<"),
    ("'≤'(a,b)", "≤"),
    ("~'$true'", "$true"),
    ("'$false' | p", "$false"),
    ("'⊥'", "⊥"),
    ("p('+'(a,b)) & ~p($sum(a,b))", "+"),
    ("![X: '$int']: p(X)", "$int"),
])
def test_a_quoted_name_the_kit_gives_a_meaning_is_refused(text, name):
    with pytest.raises(TptpParsingError) as caught:
        parse_tptp_formula(text)
    assert f"quoted TPTP name {name!r}" in str(caught.value)


@pytest.mark.parametrize("text, expected", [
    ("a = b", Atom("=", [A, B])),
    ("$less(a,b)", Atom("<", [A, B])),
    ("$true", Atom("$true", [])),
    ("p($sum(a,b))", Atom("P", [Function("+", [A, B])])),
    # As a CONSTANT these spellings mean nothing to the kit: '1' is not the number 1.
    ("p('=','1',1)", Atom("P", [Constant("="), Constant("1"), Number(1)])),
])
def test_the_words_themselves_and_constants_spelled_like_them_are_read(text, expected):
    assert parse_tptp_formula(text) == expected


# ---------------------------------------------------------------------------
# Statement names, selections, declarations
# ---------------------------------------------------------------------------

def test_a_selection_takes_every_statement_of_the_name(tmp_path):
    (tmp_path / "f.ax").write_text(
        "fof(a, axiom, p(c)).\nfof(b, axiom, r(c)).\nfof(a, axiom, q(c)).\n", encoding="utf-8")

    def read(selection):
        records = parse_tptp(f"include('f.ax', {selection}).", base_dir=str(tmp_path))
        return [(r.name, r.formula) for r in records]

    p, q, r = (Atom(n, [C]) for n in "PQR")
    assert read("[a]") == [("a", p), ("a", q)]
    # The order of the selection, and the order of the file within one name.
    assert read("[b, a]") == [("b", r), ("a", p), ("a", q)]


def test_a_statement_name_may_be_quoted_wherever_a_name_stands(tmp_path):
    (tmp_path / "f.ax").write_text(
        "fof('ax-1', axiom, p).\nfof(ax_2, axiom, q).\n", encoding="utf-8")
    [record] = parse_tptp("include('f.ax', ['ax-1']).", base_dir=str(tmp_path))
    assert (record.name, record.formula) == ("ax-1", Atom("P", []))
    # 'ax_2' and ax_2 are one word.
    [record] = parse_tptp("include('f.ax', ['ax_2']).", base_dir=str(tmp_path))
    assert record.formula == Atom("Q", [])


@pytest.mark.parametrize("typing", [
    "( human: $tType )", "human: $tType", "((human: $tType))",
])
def test_a_typing_may_stand_in_parentheses(typing):
    signature, _ = parse_tff_problem(f"tff(t, type, {typing}). tff(a, axiom, ![X: human]: p(X)).")
    assert signature.sorts == {"Human"}


def test_a_predicate_typing_in_parentheses_is_the_same_declaration():
    plain, _ = parse_tff_problem("tff(t, type, p: ($i * $i) > $o). tff(a, axiom, p(a,b)).")
    wrapped, _ = parse_tff_problem("tff(t, type, ( p: ($i * $i) > $o )). tff(a, axiom, p(a,b)).")
    assert wrapped == plain
    assert plain.predicates["P"].arity == 2


@pytest.mark.parametrize("first, second", [
    ("$i > $i", "$i"),                 # function, constant
    ("$i > $i", "$i > $o"),            # function, predicate
    ("$i", "$o"),                      # constant, proposition
    ("$tType", "$i > $o"),             # sort, predicate
    ("$tType", "$i"),                  # sort, constant
    ("$i > $i", "($i * $i) > $i"),     # two function types
])
def test_a_tf0_symbol_has_one_type_whatever_the_kinds(first, second):
    with pytest.raises(TptpParsingError, match="declared more than once"):
        parse_tff_problem(
            f"tff(d1, type, f: {first}). tff(d2, type, f: {second}). tff(a, axiom, q(a)).")


def test_the_same_declaration_twice_is_one_declaration():
    signature, _ = parse_tff_problem(
        "tff(d1, type, f: $i > $i). tff(d2, type, 'f': $i > $i). tff(a, axiom, q(f(a))).")
    assert set(signature.functions) == {"f"}


# ---------------------------------------------------------------------------
# QMLTP: the same checks, and a scan for tpi statements that knows what a statement is
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text, message", [
    ("![Xa, XA]: p(Xa, XA)", "'Xa'.*'XA'|'XA'.*'Xa'"),
    ("![Xa]: ( ?[XA]: ( r(Xa, XA) ) )", "'Xa'.*'XA'|'XA'.*'Xa'"),
    ("#box : ( foo(a) & ~'Foo'(a) )", "QMLTP predicate 'foo'.*'Foo'"),
    ("#dia : ( ~'='(a,a) )", "quoted QMLTP name '='"),
])
def test_the_qmltp_reader_refuses_what_the_tptp_reader_refuses(text, message):
    with pytest.raises(QmltpParsingError, match=message):
        parse_qmltp_formula(text)
    with pytest.raises(QmltpParsingError, match=message):
        parse_qmltp(f"qmf(a, axiom, ( {text} )).")


@pytest.mark.parametrize("text, expected", [
    # A predicate called tpi, on a line of its own inside the statement.
    ("qmf(a, axiom,\n  tpi(X)).", Atom("Tpi", [X])),
    # The word in a comment and in a quoted atom is no statement.
    ("/* the MML files use\n tpi(1,set_logic,...) */\nqmf(a, axiom, p).", Atom("P", [])),
    ("qmf(a, axiom, p('. tpi(')).", Atom("P", [Constant(". tpi(")])),
])
def test_tpi_that_is_no_statement_is_read(text, expected):
    assert parse_qmltp(text).formulas[0].formula == expected


@pytest.mark.parametrize("text", [
    "tpi(1,set_logic,modal([cumulative,rigid,local],[(fool,s4)])). qmf(a, axiom, p).",
    "qmf(a, axiom, p).tpi(1,set_logic,modal([cumulative,rigid,local],[(fool,s4)])).",
    "% header\rtpi(1,set_logic,modal([constant],[(a,s4)])).\rqmf(a, axiom, p).",
])
def test_a_tpi_statement_is_refused_by_name_wherever_it_stands(text):
    with pytest.raises(NotImplementedError, match="tpi"):
        parse_qmltp(text)


def test_the_written_name_of_a_premise_reads_back():
    """The kit's own problem writer quotes a premise name that is no lower-case word."""
    from unicode_logic_kit.atp import generate_tptp_problem_with_mapping

    premise = Quantifier("∀", X, Implies(Atom("P", [X]), Atom("Q", [X])))
    text = generate_tptp_problem_with_mapping(
        [premise], Atom("Q", [C]), premise_names=["ax-1"])[0]
    records = parse_tptp(text)
    assert [r.name for r in records][0] == "ax-1"
    assert records[0].formula == premise


# ---------------------------------------------------------------------------
# A dollar-word has one number of arguments
# ---------------------------------------------------------------------------

#: TPTP's words for the comparisons and the arithmetic functions (TPTP language, "Arithmetic
#: predicates and functions"), with the kit symbol of each.
DOLLAR_WORDS = [
    ("$less(a,b)", Atom("<", [A, B])),
    ("$lesseq(a,b)", Atom("≤", [A, B])),
    ("$greater(a,b)", Atom(">", [A, B])),
    ("$greatereq(a,b)", Atom("≥", [A, B])),
    ("p($sum(a,b))", Atom("P", [Function("+", [A, B])])),
    ("p($difference(a,b))", Atom("P", [Function("-", [A, B])])),
    ("p($uminus(a))", Atom("P", [Function("-", [A])])),
    ("p($product(a,b))", Atom("P", [Function("*", [A, B])])),
    ("p($quotient(a,b))", Atom("P", [Function("/", [A, B])])),
    ("p($difference(a,$uminus(b)))", Atom("P", [Function("-", [A, Function("-", [B])])])),
]


@pytest.mark.parametrize("text, expected", DOLLAR_WORDS)
def test_a_dollar_word_is_read_as_the_symbol_that_is_written_with_it(text, expected):
    assert parse_tptp_formula(text) == expected
    assert expected.to_tptp() == text


@pytest.mark.parametrize("text, word, takes, given", [
    ("$less(a)", "$less", 2, 1),
    ("$less", "$less", 2, 0),
    ("$greatereq(a,b,c)", "$greatereq", 2, 3),
    ("p($sum(a,b,c))", "$sum", 2, 3),
    ("p($difference(a))", "$difference", 2, 1),         # the minus of one argument is $uminus
    ("p($uminus(a,b))", "$uminus", 1, 2),
    ("$product(a) = b", "$product", 2, 1),
])
def test_a_dollar_word_at_another_number_of_arguments_is_refused_by_name(
        text, word, takes, given):
    with pytest.raises(TptpParsingError) as caught:
        parse_tptp_formula(text)
    assert f"'{word}' takes {takes} argument(s), and the text gives it {given}" in str(caught.value)


@pytest.mark.parametrize("text", ["$sum(a,b)", "p($less(a,b))", "$distinct(a,b)", "p($floor(a))"])
def test_a_dollar_word_the_kit_has_no_symbol_for_in_that_place_is_refused(text):
    with pytest.raises(TptpParsingError, match="unsupported TPTP dollar-word"):
        parse_tptp_formula(text)
