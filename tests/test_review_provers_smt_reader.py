"""The reader of Z3 expressions and SMT-LIB texts keeps the meaning of the text, or refuses it by name.

Every expected value is worked out by hand from the SMT-LIB text; the derivation stands with the case.
"""

import pytest
import z3

from unicode_logic_kit import from_z3, parse_smtlib
from unicode_logic_kit.atp.z3_arith import is_satisfiable_arith, is_valid_arith
from unicode_logic_kit.atp.z3_models import is_satisfiable, is_valid
from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Function, Iff, Implies, Not, Number, Or, Quantifier, SortedConstant, SortedQuantifier,
    Variable,
)
from unicode_logic_kit.semantics.truthtable import is_tautology

TRUE, FALSE = Atom("$true", []), Atom("$false", [])
X, X0 = Variable("x"), Variable("x0")
ONE_SORT = "(declare-sort S 0)(declare-fun p (S) Bool)(declare-fun a () S)(declare-fun b () S)"
TWO_SORTS = "(declare-sort A 0)(declare-sort B 0)"


def conjunction(text):
    """All the assertions of ``text`` as one formula."""
    first, *rest = parse_smtlib(text)
    for node in rest:
        first = And(first, node)
    return first


def p(term):
    return Atom("p", [term])


# --- a bound variable never captures an outer one ------------------------------------------------

def test_a_let_that_carries_an_outer_variable_under_a_binder_of_its_name():
    # y stands for p of the OUTER x, so the text says: some element has p and some element has not.
    # {0, 1} with p = {0}, a = 0, b = 1 is a model of all four assertions.
    text = ONE_SORT + ("(assert (not (= a b)))(assert (p a))(assert (not (p b)))"
                       "(assert (exists ((x S)) (let ((y (p x))) (exists ((x S)) (and y (not (p x)))))))")
    assert parse_smtlib(text)[3] == Quantifier("∃", X, Quantifier("∃", X0, And(p(X), Not(p(X0)))))
    assert is_satisfiable(conjunction(text))


def test_two_binders_of_one_block_and_a_binder_that_needs_no_new_name():
    # ∃x ∀x' R(x, x'), built with two binders called x.
    nested = z3.parse_smt2_string(
        "(declare-sort S 0)(declare-fun R (S S) Bool)"
        "(assert (exists ((x S)) (let ((y x)) (forall ((x S)) (R y x)))))")[0]
    assert from_z3(nested) == Quantifier("∃", X, Quantifier("∀", X0, Atom("R", [X, X0])))
    # The inner scope does not refer to the outer x, so shadowing is harmless and the name stays.
    shadow = parse_smtlib("(declare-sort S 0)(declare-fun q (S) Bool)"
                          "(assert (forall ((x S)) (and (q x) (exists ((x S)) (q x)))))")
    assert shadow == [Quantifier("∀", X, And(Atom("q", [X]), Quantifier("∃", X, Atom("q", [X]))))]
    # The minted name avoids every name of the text: x0 is taken by a constant here.
    [both] = parse_smtlib("(declare-sort S 0)(declare-fun R (S S) Bool)(declare-fun x0 () S)"
                          "(assert (exists ((x S)) (let ((y x)) (exists ((x S)) (and (R y x) (R x x0))))))")
    assert both.formula.variable == Variable("x1")


# --- only a declared symbol is a symbol of the kit -----------------------------------------------

@pytest.mark.parametrize("text, named", [
    ('(assert (not (= "ab" "cd")))', "String"),
    ("(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))(declare-fun x () L)(assert ((_ is nil) x))", "'is'"),
    ("(declare-fun v () (_ BitVec 8))(assert (= ((_ extract 3 0) v) #x0))", "BitVec"),
    ("(declare-fun v () (Array Int Int))(assert (= (select v 1) 2))", "'select'"),
    ("(assert (not (= (mod 7 2) 1)))", "mod"),
    ("(assert (= (div 7 2) 3))", "div"),
    ("(declare-fun r () Real)(assert (is_int r))", "is_int"),
    ("(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (f (- n 1))))(assert (= (f 3) 1))", "'f'"),
], ids=["string", "datatype", "bit-vector", "array", "mod", "div", "is_int", "define-fun-rec"])
def test_an_interpreted_operator_or_sort_without_a_counterpart_is_refused_by_name(text, named):
    with pytest.raises(TypeError, match="from_z3") as refusal:
        parse_smtlib(text)
    assert named in str(refusal.value)


def test_integers_next_to_reals_are_refused():
    # No integer lies strictly between 1 and 1.5; among the reals 1.2 does. Neither reading of n is the text.
    with pytest.raises(TypeError, match="integer"):
        parse_smtlib("(declare-fun n () Int)(assert (> n 1))(assert (< n 1.5))")


def test_a_whole_numeral_in_a_real_text_is_the_number():
    # Z3 inserts to_real around the 1; the text says x > 1 over the reals, so x < 2 is consistent with it.
    text = "(declare-fun x () Real)(assert (> x 1))(assert (< x 2))"
    assert parse_smtlib(text)[0] == Atom(">", [Constant("x"), Number(1)])
    assert is_satisfiable_arith(conjunction(text)) and not is_satisfiable_arith(conjunction(text), sort="int")


def test_ite_over_formulas_is_its_two_implications():
    P, Q, R = Atom("p", []), Atom("q", []), Atom("r", [])
    text = "(declare-fun p () Bool)(declare-fun q () Bool)(declare-fun r () Bool)(assert (ite p q r))"
    assert parse_smtlib(text) == [And(Implies(P, Q), Implies(Not(P), R))]


def test_ite_over_terms_is_split_into_the_cases_of_its_atom():
    # With p true, ite(p, a, b) is a, so its difference from a is a contradiction; with b it is not.
    declared = "(declare-fun c () Bool)" + ONE_SORT
    assert not is_satisfiable(conjunction(declared + "(assert c)(assert (not (= (ite c a b) a)))"))
    assert is_satisfiable(conjunction(declared + "(assert c)(assert (not (= (ite c a b) b)))"))
    # One condition, two terms: only the two cases in which it has one value.
    [atom] = parse_smtlib(declared + "(assert (= (ite c a b) (ite c b a)))")
    c, a, b = Atom("c", []), Constant("a"), Constant("b")
    assert atom == And(Implies(c, Atom("=", [a, b])), Implies(Not(c), Atom("=", [b, a])))


def test_the_absolute_value():
    # |x| = 2 has the solutions 2 and -2 and no other.
    text = "(declare-fun x () Int)(assert (= (abs x) 2))(assert (not (= x 2)))"
    assert is_satisfiable_arith(conjunction(text), sort="int")
    assert not is_satisfiable_arith(conjunction(text + "(assert (not (= x (- 2))))"), sort="int")


# --- n-ary operators -----------------------------------------------------------------------------

@pytest.mark.parametrize("text, valid", [
    ("(assert (= (+ 1 2 3) 6))", True),               # 1 + 2 + 3 = 6
    ("(assert (= (* 2 3 4) 24))", True),              # 2 * 3 * 4 = 24
    ("(assert (= (* 2.0 3.0 4.0) 25.0))", False),
    ("(assert (= (- 10 1 2 3) 4))", True),            # ((10 - 1) - 2) - 3 = 4
])
def test_an_n_ary_arithmetic_operator_is_folded_into_the_binary_one(text, valid):
    [formula] = parse_smtlib(text)
    assert is_valid_arith(formula) is valid


def test_the_fold_is_the_one_of_the_parser():
    [formula] = parse_smtlib("(assert (= (+ 1 2 3) 6))")
    assert formula.args[0] == Function("+", [Function("+", [Number(1), Number(2)]), Number(3)])


@pytest.mark.parametrize("expr, expected", [
    (z3.And([]), TRUE),                               # no conjunct fails
    (z3.Or([]), FALSE),                               # no disjunct holds
    (z3.Distinct(z3.Int("a")), TRUE),                 # no pair is equal
    (z3.Implies(z3.Bool("p"), z3.And([])), Implies(Atom("p", []), TRUE)),
], ids=["and", "or", "distinct", "nested"])
def test_a_fold_over_nothing_is_the_neutral_element(expr, expected):
    assert from_z3(expr) == expected


# --- Booleans ------------------------------------------------------------------------------------

BOOLEANS = "(declare-fun p () Bool)(declare-fun q () Bool)(declare-fun r () Bool)"


def test_distinct_on_booleans_is_a_statement_about_truth_values():
    P, Q = Atom("p", []), Atom("q", [])
    [two] = parse_smtlib(BOOLEANS + "(assert (distinct p q))")
    assert is_tautology(Iff(two, Not(Iff(P, Q))))
    # Three truth values cannot be pairwise different, there are only two.
    [three] = parse_smtlib(BOOLEANS + "(assert (distinct p q r))")
    assert is_tautology(Not(three))


def test_a_quantifier_over_a_boolean_is_its_two_instances():
    # ∀p (p ∨ ¬p) holds for both values; ∀p p fails for ⊥, ∃p p holds for ⊤.
    [excluded_middle] = parse_smtlib("(assert (forall ((p Bool)) (or p (not p))))")
    assert excluded_middle == And(Or(TRUE, Not(TRUE)), Or(FALSE, Not(FALSE)))
    assert is_valid(excluded_middle)
    [every] = parse_smtlib("(assert (forall ((p Bool)) p))")
    [some] = parse_smtlib("(assert (exists ((p Bool)) p))")
    assert not is_satisfiable(every) and is_valid(some)


def test_a_block_that_binds_an_individual_and_a_boolean():
    # ∀x ∃v (v ↔ p(x)): v can always be chosen as the value of p(x).
    [formula] = parse_smtlib(ONE_SORT + "(assert (forall ((x S)) (exists ((v Bool)) (= v (p x)))))")
    assert formula == Quantifier("∀", X, Or(Iff(TRUE, p(X)), Iff(FALSE, p(X))))
    assert is_valid(formula)


def test_too_many_nested_booleans_are_refused_and_not_expanded_for_ever():
    names = [f"v{i}" for i in range(40)]
    text = f"(assert (forall ({' '.join(f'({n} Bool)' for n in names)}) (or {' '.join(names)})))"
    with pytest.raises(TypeError, match="Boolean"):
        parse_smtlib(text)


def test_a_truth_value_as_an_argument_is_refused():
    with pytest.raises(TypeError, match="place of a term"):
        parse_smtlib("(declare-fun P (Bool) Bool)(assert (P true))")


# --- sorts and names -----------------------------------------------------------------------------

def test_two_sorts_stay_two_sorts():
    # |A| = 1 and |B| = 2 is a model.
    text = TWO_SORTS + ("(declare-fun b1 () B)(declare-fun b2 () B)"
                        "(assert (forall ((x A)(y A)) (= x y)))(assert (not (= b1 b2)))")
    every, different = parse_smtlib(text)
    y = Variable("y")
    assert every == SortedQuantifier("∀", X, "A", SortedQuantifier("∀", y, "A", Atom("=", [X, y])))
    assert different == Not(Atom("=", [SortedConstant("b1", "B"), SortedConstant("b2", "B")]))
    assert is_satisfiable(conjunction(text))
    # Two elements of A are still a contradiction.
    assert not is_satisfiable(conjunction(
        text + "(declare-fun a1 () A)(declare-fun a2 () A)(assert (not (= a1 a2)))"))


def test_one_name_over_two_sorts_is_two_symbols():
    # q true on all of A and false somewhere in B is a model.
    text = TWO_SORTS + ("(declare-fun q (A) Bool)(declare-fun q (B) Bool)"
                        "(assert (and (forall ((x A)) (q x)) (exists ((x B)) (not (q x)))))")
    [formula] = parse_smtlib(text)
    assert formula == And(SortedQuantifier("∀", X, "A", Atom("q", [X])),
                          SortedQuantifier("∃", X, "B", Not(Atom("q_2", [X]))))
    assert is_satisfiable(formula)


def test_the_constants_of_one_name_over_two_sorts_are_two():
    a, b = z3.DeclareSort("A"), z3.DeclareSort("B")
    f, g = z3.Function("f", a, z3.BoolSort()), z3.Function("g", b, z3.BoolSort())
    formula = from_z3(z3.And(f(z3.Const("c", a)), g(z3.Const("c", b))))
    assert formula == And(Atom("f", [Constant("c")]), Atom("g", [Constant("c_2")]))


def test_a_sort_is_not_the_predicate_of_its_name():
    # A sort of the kit is the unary predicate of its name, so the user's predicate A needs another name than
    # the sort: "nothing in A has the property A" is satisfiable, the guard A(x) ∧ ¬A(x) would not be.
    text = TWO_SORTS + ("(declare-fun A (A) Bool)(declare-fun b () B)(declare-fun Q (B) Bool)"
                        "(assert (Q b))(assert (exists ((x A)) (not (A x))))")
    assert is_satisfiable(conjunction(text))


def test_a_function_into_a_quantified_sort_of_several_is_refused():
    # Every B is q, and f(a) is a B, so ¬q(f(a)) is a contradiction that a formula without the typing of f
    # does not have.
    with pytest.raises(TypeError, match="several sorts"):
        parse_smtlib(TWO_SORTS + "(declare-fun f (A) B)(declare-fun a () A)(declare-fun q (B) Bool)"
                                 "(assert (forall ((x B)) (q x)))(assert (not (q (f a))))")


def test_a_declared_sort_next_to_the_numbers():
    # Everybody is older than 17 and ann is 17 years old.
    text = ("(declare-sort Person 0)(declare-fun age (Person) Int)(declare-fun ann () Person)"
            "(assert (forall ((x Person)) (> (age x) 17)))(assert (= (age ann) 17))")
    assert parse_smtlib(text)[0] == SortedQuantifier(
        "∀", X, "Person", Atom(">", [Function("age", [X]), Number(17)]))
    assert not is_satisfiable_arith(conjunction(text), sort="int")


@pytest.mark.parametrize("name", ["$false", "$true", "⊥", "⊤"])
@pytest.mark.parametrize("negated", [False, True])
def test_a_proposition_named_like_a_truth_constant_is_a_proposition(name, negated):
    letter = z3.Bool(name)
    # A free letter can be true and can be false.
    assert is_satisfiable(from_z3(z3.Not(letter) if negated else letter))


def test_a_declared_symbol_named_like_an_operator_is_not_the_operator():
    # The declared |=| and |<| are arbitrary relations: they need not be reflexive or irreflexive.
    # Z3 5 refuses to declare them; what it reads, it reads so.
    for text, satisfiable in [
        ("(declare-sort S 0)(declare-fun |=| (S S) Bool)(declare-fun a () S)(assert (not (|=| a a)))",
         is_satisfiable),
        ("(declare-fun |<| (Int Int) Bool)(declare-fun n () Int)(assert (|<| n n))(assert (< n 3))",
         lambda formula: is_satisfiable_arith(formula, sort="int")),
    ]:
        try:
            formula = conjunction(text)
        except z3.Z3Exception as refusal:
            assert z3.get_version()[0] >= 5 and "builtin symbol" in str(refusal)
        else:
            assert satisfiable(formula)


def test_the_text_of_a_kit_formula_keeps_its_uninterpreted_order():
    order = Atom("<", [Constant("a"), Constant("b")])
    assert from_z3(order.to_z3()) == order


def test_reading_a_text_leaves_no_trace_in_later_answers(tmp_path):
    # Z3 keeps a recursive function with its context, and lists it in every later model there. The
    # countermodel of P(a) interprets P and a and nothing else, whatever was read before it.
    from unicode_logic_kit.atp.protocol import run_backend
    from unicode_logic_kit.atp.z3_input import load_smtlib

    text = ("(declare-sort S 0)(declare-fun Q (S) Bool)(declare-const c S)"
            "(define-fun-rec {f} ((n Int)) Int (ite (<= n 0) 0 ({f} (- n 1))))(assert (Q c))")
    file = tmp_path / "text.smt2"
    file.write_text(text.format(f="left_by_a_file"), encoding="utf-8")
    assert parse_smtlib(text.format(f="left_by_a_text")) == load_smtlib(str(file)) == [Atom("Q", [Constant("c")])]
    verdict = run_backend("z3", Atom("P", [Constant("a")]))
    assert set(verdict.countermodel["assignment"]) == {"P", "a"}
