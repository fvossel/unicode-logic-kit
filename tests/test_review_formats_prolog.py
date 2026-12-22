r"""A Prolog clause is read, and written, as Prolog runs it.

Expected formulas and texts are worked out from Prolog's own rules: ``\+ G`` succeeds when
no instance of ``G`` is provable, goals are called from left to right, a predicate the
system defines is not the program's, an escape in a quoted atom stands for a character, and
two variables with two names are two variables.
"""

import pytest

from unicode_logic_kit import is_valid
from unicode_logic_kit.fol._truth_constants import FALSE, TRUE
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Implies, Not, Or, Quantifier, Variable,
)
from unicode_logic_kit.fol.prolog_export import PrologExportError, formula_to_prolog_clause
from unicode_logic_kit.fol.prolog_input import (
    PrologParsingError, parse_prolog_clause, parse_prolog_program,
)

X, Y, Z = Variable("x"), Variable("y"), Variable("z")
A, B = Constant("a"), Constant("b")


def P(*args):
    return Atom("P", list(args))


def Q(*args):
    return Atom("Q", list(args))


def R(*args):
    return Atom("R", list(args))


def some(variable, body):
    return Quantifier("∃", variable, body)


def read(text, mode="body"):
    return parse_prolog_clause(text, mode=mode, negation_as_failure="classical")


# ---------------------------------------------------------------------------
# Variables of a negated goal
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("body, expected", [
    # Only the negated goal uses Y: no Y at all with q(X, Y).
    ("p(X), \\+ q(X, Y)", And(P(X), Not(some(Y, Q(X, Y))))),
    ("\\+ q(X, Y), p(X)", And(Not(some(Y, Q(X, Y))), P(X))),
    # Each occurrence of '_' is a variable of its own; both are local.
    ("\\+ q(_, _)", Not(some(Variable("_g1"), some(Variable("_g2"), Q(
        Variable("_g1"), Variable("_g2")))))),
    # Y has a value when the negation is called, so it is the same Y.
    ("q(X, Y), \\+ r(Y)", some(Y, And(Q(X, Y), Not(R(Y))))),
    # Two negated goals: neither gives Y a value, so each has its own.
    ("\\+ q(X, Y), \\+ r(Y)", And(Not(some(Y, Q(X, Y))), Not(some(Y, R(Y))))),
    # Inside the negation q gives Y its value; the inner negation keeps that Y.
    ("\\+ (q(X, Y), \\+ r(Y))", Not(some(Y, And(Q(X, Y), Not(R(Y)))))),
    # \+ \+ G: there is a Y with q(X, Y), and Y has no value afterwards.
    ("\\+ \\+ q(X, Y)", Not(Not(some(Y, Q(X, Y))))),
    # Both branches give Y a value.
    ("(q(X, Y) ; r(Y)), \\+ p(Y)", some(Y, And(Or(Q(X, Y), R(Y)), Not(P(Y))))),
    # The two branches are alternatives: Y is local to the negation of the first one.
    ("(\\+ q(X, Y) ; r(Y))", some(Y, Or(Not(some(Y, Q(X, Y))), R(Y)))),
    # not/1 is the other spelling of \+.
    ("p(X), not(q(X, Y))", And(P(X), Not(some(Y, Q(X, Y))))),
    ("p(X), not((q(X, Y), r(Y)))", And(P(X), Not(some(Y, And(Q(X, Y), R(Y)))))),
])
def test_a_variable_of_a_negated_goal_is_read_where_it_gets_its_value(body, expected):
    assert read(f"h(X) :- {body}.") == expected


def test_the_childless_are_those_without_a_child():
    """person(a), person(b), parent(a, b), and parent complete: a has a child, b has none.
    The clause must not make a childless (a is no parent OF A)."""
    clause = read("childless(X) :- person(X), \\+ parent(X, _).", mode="clause")
    facts = And(And(Atom("Person", [A]), Atom("Person", [B])), Atom("Parent", [A, B]))
    complete = Quantifier("∀", X, Quantifier("∀", Y, Implies(
        Atom("Parent", [X, Y]), And(Atom("=", [X, A]), Atom("=", [Y, B])))))
    distinct = Atom("≠", [A, B])
    program = And(And(And(facts, complete), distinct), clause)
    assert is_valid(Implies(program, Atom("Childless", [B])))
    assert not is_valid(Implies(program, Atom("Childless", [A])))


@pytest.mark.parametrize("body", [
    "\\+ q(X, Y), r(Y)",                       # r gives Y a value only after the negation
    "(r(Y) ; p(X)), \\+ q(X, Y)",              # only one branch gives it one
    "\\+ (\\+ q(X, Y), r(Y))",                 # the same inside a negation
    "(\\+ q(X, Y) ; p(X)), r(Y)",
])
def test_a_negation_called_too_early_is_refused(body):
    with pytest.raises(PrologParsingError, match=r"variable\(s\) y .*in front of the negation"):
        read(f"h(X) :- {body}.")


@pytest.mark.parametrize("formula, text", [
    # ¬∃y is what \+ says, with a variable of its own.
    (Implies(And(P(X), Not(some(Y, Q(X, Y)))), R(X)), "r(V0) :- p(V0), \\+ q(V0, V1)."),
    # The quantifier reuses the name of a variable of the clause: still its own variable.
    (Implies(And(Q(X, Y), Not(some(Y, Q(Y, X)))), R(X)), "r(V0) :- q(V0, V1), \\+ q(V2, V0)."),
    # y gets its value from q, whichever way round the conjunction is written.
    (Implies(And(Q(X, Y), Not(P(Y))), R(X)), "r(V0) :- q(V0, V1), \\+ p(V1)."),
    (Implies(And(Not(P(Y)), Q(X, Y)), R(X)), "r(V0) :- q(V0, V1), \\+ p(V1)."),
    # The disjunction waits for y as well.
    (Implies(And(Or(Not(P(Y)), P(X)), Q(X, Y)), R(X)),
     "r(V0) :- q(V0, V1), (\\+ p(V1) ; p(V0))."),
    # The same for a variable of the head, so that r(X) can also be asked with X open.
    (Implies(And(Not(P(X)), Q(X, Y)), R(X)), "r(V0) :- q(V0, V1), \\+ p(V0)."),
    # A variable of the head that no positive goal binds is given with the call.
    (Implies(Not(Q(X, Y)), Atom("S", [X, Y])), "s(V0, V1) :- \\+ q(V0, V1)."),
])
def test_a_negated_atom_is_written_where_its_variables_have_a_value(formula, text):
    assert formula_to_prolog_clause(formula, negation_as_failure="classical") == text
    # What is written reads back as an equivalent formula.
    closed = formula
    for variable in (Y, X):
        closed = Quantifier("∀", variable, closed)
    back = parse_prolog_clause(text, negation_as_failure="classical")
    assert is_valid(And(Implies(closed, back), Implies(back, closed)))


@pytest.mark.parametrize("body", [
    And(P(X), Not(Q(X, Y))),                   # "somebody x is no parent of"
    Or(And(P(X), Not(P(Y))), Q(X, Y)),         # y has a value in the other branch only
    And(Not(Q(X, Y)), Not(P(Y))),
])
def test_a_negated_atom_whose_variable_gets_no_value_is_refused(body):
    with pytest.raises(PrologExportError, match="variable\\(s\\) y .*ANY instance"):
        formula_to_prolog_clause(Implies(body, R(X)), negation_as_failure="classical")


# ---------------------------------------------------------------------------
# Predicates Prolog defines itself
# ---------------------------------------------------------------------------

def test_true_and_fail_are_the_truth_constants():
    assert read("p(X) :- true.") == TRUE
    assert read("p(X) :- q(X), fail.") == And(Q(X), FALSE)
    assert read("p(X) :- false ; q(X).") == Or(FALSE, Q(X))
    # p(X) :- true. says that everything is a P.
    assert is_valid(Implies(read("p(X) :- true.", mode="clause"), P(A)))


@pytest.mark.parametrize("goal", ["not(q(X))", "'not'(q(X))", "not((q(X), r(X)))"])
def test_not_is_negation_as_failure_and_takes_its_opt_in(goal):
    with pytest.raises(PrologParsingError, match="closed world assumption"):
        parse_prolog_clause(f"p(X) :- r(X), {goal}.")


@pytest.mark.parametrize("goal, name", [
    ("call(q(X))", "call/1"),
    ("call(q, X)", "call/2"),
    ("forall(q(X, Y), s(Y))", "forall/2"),
    ("findall(Y, (q(X, Y), r(Y)), L)", "findall/3"),      # its goal is no term of the kit
    ("atom(X)", "atom/1"),
    ("'is'(X, 1)", "is/2"),
    ("'='(X, Y)", "=/2"),
    ("'\\\\='(X, Y)", r"\\=/2"),
    ("halt", "halt/0"),
])
def test_a_goal_that_calls_a_built_in_is_refused_by_name(goal, name):
    with pytest.raises(PrologParsingError, match=f"{name} at position .* Prolog itself defines"):
        read(f"p(X) :- r(X), {goal}.")


@pytest.mark.parametrize("clause", ["atom(c1).", "true.", "fail :- q(a).", "not(a)."])
def test_a_clause_for_a_built_in_is_refused(clause):
    with pytest.raises(PrologParsingError, match="no clause can define it again"):
        read(clause)


@pytest.mark.parametrize("text, expected", [
    # The number of arguments is part of the name: these are the program's own.
    ("p(X) :- atom(X, Y).", some(Y, Atom("Atom", [X, Y]))),
    ("p(X) :- true(X).", Atom("True", [X])),
    ("p(X) :- not(X, a).", Atom("Not", [X, A])),
    # So is a constant or function of such a name, and a library predicate.
    ("p(X) :- q(atom, true).", Q(Constant("atom"), Constant("true"))),
    ("p(X) :- member(X, a).", Atom("Member", [X, A])),
])
def test_a_name_that_is_no_built_in_is_read(text, expected):
    assert read(text) == expected


@pytest.mark.parametrize("formula, name", [
    (Atom("Atom", [Constant("c1")]), "atom/1"),
    (Implies(Atom("Atom", [X]), Atom("Thing", [X])), "atom/1"),
    (Atom("Is", [A, B]), "is/2"),
    (Implies(Atom("Not", [X]), P(X)), "not/1"),
    (Implies(Atom("Fail", []), Atom("R", [])), "fail/0"),
    (Atom("True", []), "true/0"),
    (Atom("Table", [A]), "table/1"),
])
def test_a_predicate_is_never_written_as_a_built_in(formula, name):
    with pytest.raises(PrologExportError, match=f"{name}, which is a predicate Prolog itself"):
        formula_to_prolog_clause(formula)


def test_the_other_arities_of_a_built_in_name_are_written():
    assert formula_to_prolog_clause(Atom("Atom", [A, B])) == "atom(a, b)."
    assert formula_to_prolog_clause(P(Constant("atom"))) == "p(atom)."


# ---------------------------------------------------------------------------
# Names
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("written, name", [
    (r"'a\nb'", "a\nb"),              # a line feed, not the letter n
    (r"'a\tb'", "a\tb"),
    (r"'a\\b'", "a\\b"),
    (r"'it\'s'", "it's"),
    ("'it''s'", "it's"),              # a doubled quote is one quote
    (r"'\x41\b'", "Ab"),              # hexadecimal 41 = 65 = A
    (r"'\x41\'", "A"),                # the last backslash closes the escape, not the quote
    (r"'\101\b'", "Ab"),              # octal 101 = 65
    ("'a\\\nb'", "ab"),               # a backslash at the end of a line continues it
    (r"'\u03b2x'", "βx"),
])
def test_an_escape_is_the_character_it_stands_for(written, name):
    assert read(f"p({written}).") == P(Constant(name))
    # The clause splitter reads the same atom: the period after it ends the clause.
    assert parse_prolog_program(f"p({written}). q({written}).") == [
        P(Constant(name)), Q(Constant(name))]


@pytest.mark.parametrize("written", [r"'a\qb'", r"'a\8b'", r"'\x110000\'", r"'\xd800\'"])
def test_an_escape_prolog_does_not_define_is_refused(written):
    with pytest.raises(PrologParsingError, match="escape"):
        read(f"p({written}).")


@pytest.mark.parametrize("name, written", [
    ("a\nb", r"'a\nb'"), ("a\tb", r"'a\tb'"), ("it's", r"'it\'s'"), ("a\\b", r"'a\\b'"),
    ("\x01", "'\\x1\\'"), ("βx", "'βx'"),
])
def test_a_name_is_written_so_that_it_reads_back(name, written):
    text = formula_to_prolog_clause(P(Constant(name)))
    assert text == f"p({written})."
    assert read(text) == P(Constant(name))


@pytest.mark.parametrize("text, expected", [
    # _g1 is the program's own variable; '_' is another one.
    ("p(_, _g1).", P(Variable("_g2"), Variable("_g1"))),
    ("p(_g2, _, _).", P(Variable("_g2"), Variable("_g1"), Variable("_g3"))),
    # The other variable comes later in the clause.
    ("p(_) :- q(_g1).", None),
])
def test_an_anonymous_variable_is_none_of_the_clauses_own(text, expected):
    if expected is not None:
        assert read(text) == expected
    else:
        clause = read(text, mode="clause")
        assert clause == Quantifier("∀", Variable("_g1"), Quantifier("∀", Variable("_g2"),
                                    Implies(Q(Variable("_g1")), P(Variable("_g2")))))


def test_two_predicates_of_a_program_stay_two():
    with pytest.raises(PrologParsingError, match="'foo'.*'Foo'"):
        read("'Foo'(a) :- foo(a).")
    with pytest.raises(PrologParsingError, match="'foo'.*'Foo'"):
        parse_prolog_program("foo(a). p(X) :- 'Foo'(X).")
    assert read("'foo'(a) :- foo(b).") == Atom("Foo", [B])      # one name, two spellings


@pytest.mark.parametrize("clause", ["p :- '$true'.", "p('+'(a, b)).", "p :- '≤'(a, b)."])
def test_a_quoted_name_without_a_meaning_is_not_given_one(clause):
    with pytest.raises(PrologParsingError, match="quoted Prolog name"):
        read(clause)
