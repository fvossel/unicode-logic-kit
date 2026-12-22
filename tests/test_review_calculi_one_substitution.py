"""The proof checkers instantiate with the kit's one substitution, which captures no name.

``f(|{y : P(y)}|)`` is a term with a free predicate. Under ``∃P`` it needs that binder renamed, as
a term with a free variable ``x`` does under ``∃x``.
"""

import pytest

from unicode_logic_kit.ace import AceUnsupportedError, ace_drs_to_formula, parse_ape_drs
from unicode_logic_kit.atp.fitch import (
    Proof, Subproof, _alpha_equal, _subst_var, flag, line, premise, verify_proof,
)
from unicode_logic_kit.atp.fitch_search import find_fitch_proof
from unicode_logic_kit.atp.lj import verify_lj_proof
from unicode_logic_kit.atp.sequent import (
    Comprehension, Derivation, Sequent, verify_sequent_proof,
)
from unicode_logic_kit.fol.nodes import (
    And, Application, Atom, Cardinality, Constant, Down, Function, Lambda, LambdaVar, Nominal, Not,
    Quantifier, SecondOrderQuantifier, Variable, substitute,
)

x, y = Variable("x"), Variable("y")


def size(p):
    """``f(|{y : p(y)}|)``"""
    return Function("f", (Cardinality(y, Atom(p, (y,))),))


def some(p, body):
    return SecondOrderQuantifier("∃", p, 1, body)


def differ(s, t):
    return Not(Atom("=", (s, t)))


# "No x is f(|P|) for every P": true where f gives two sizes two values. Its instance at f(|P|),
# with P free, says that some Q has f(|P|) ≠ f(|Q|). With the free P captured by ∃P it would say
# that some P has f(|P|) ≠ f(|P|), which is false in every structure.
PREMISE = Quantifier("∀", x, some("P", differ(x, size("P"))))
CAPTURED = some("P", differ(size("P"), size("P")))
INSTANCES = [some(q, differ(size("P"), size(q))) for q in ("Q", "P_0", "X_0")]


def _fitch(instance):
    return verify_proof(Proof((premise(1, PREMISE),),
                              (line(2, instance, "∀E", 1, extra=(size("P"),)),))).ok


def _sequent(verify):
    def check(instance):
        leaf = Derivation(Sequent((instance,), (instance,)), "Ax")
        return verify(Derivation(Sequent((PREMISE,), (instance,)), "∀L", (leaf,), (size("P"),))).ok
    return check


@pytest.mark.parametrize("licensed", [_fitch, _sequent(verify_sequent_proof),
                                      _sequent(verify_lj_proof)], ids=["fitch", "lk", "lj"])
def test_an_instance_whose_predicate_is_captured_is_no_instance(licensed):
    assert not licensed(CAPTURED)
    assert all(licensed(instance) for instance in INSTANCES)    # whatever the binder is called


def test_the_checkers_and_the_kit_have_one_substitution():
    # ↓i binds the nominal i, and the i of the term is another one
    under_down = Down(Nominal("i"), And(Nominal("i"), Atom("Q", (x,))))
    term = Function("f", (Cardinality(y, Nominal("i")),))
    got = _subst_var(under_down, x, term)
    assert got == substitute(under_down, x, term)
    assert got.variable != Nominal("i") and got.formula == And(got.variable, Atom("Q", (term,)))


def test_formulas_are_equal_up_to_the_name_of_every_binder():
    def down(i, body):
        return Down(Nominal(i), Nominal(body))

    def both(p, q, first, second):
        return some(p, some(q, And(Atom(first, (x,)), Atom(second, (y,)))))

    assert _alpha_equal(some("P", Atom("P", (x,))), some("X_0", Atom("X_0", (x,))))
    assert _alpha_equal(both("P", "Q", "P", "Q"), both("Q", "P", "Q", "P"))
    assert _alpha_equal(down("i", "i"), down("j", "j"))
    assert _alpha_equal(And(down("i", "i"), Nominal("i")), And(down("j", "j"), Nominal("i")))
    # the order of the binders, and which name is free, are no matter of spelling
    assert not _alpha_equal(both("P", "Q", "P", "Q"), both("P", "Q", "Q", "P"))
    assert not _alpha_equal(some("P", Atom("Q", (x,))), some("Q", Atom("Q", (x,))))
    assert not _alpha_equal(some("P", Atom("X_0", (x,))), some("P", Atom("P", (x,))))
    assert not _alpha_equal(down("i", "j"), down("j", "j"))


def test_the_search_gives_up_on_a_formula_no_rule_takes_apart():
    # an unreduced application is neither a literal nor anything a Fitch rule has as its premise
    applied = Application(Lambda(LambdaVar("z"), Atom("Q", (LambdaVar("z"),))), Constant("a"))
    assert find_fitch_proof([applied], Atom("R", ())) is None
    assert find_fitch_proof([applied], applied) is not None


def test_what_is_read_back_as_a_variable_is_one():
    a = Constant("a").to_dict()
    with pytest.raises(ValueError, match="Constant"):
        Comprehension.from_dict({"params": [a], "body": Atom("P", (x,)).to_dict()})
    box = Subproof(assumption=flag(1, x), body=(line(2, Atom("P", (x,)), "Reit", 1),), flag=x)
    assert Subproof.from_dict(box.to_dict()) == box
    with pytest.raises(ValueError, match="Constant"):
        Subproof.from_dict({**box.to_dict(), "flag": a})


def test_a_counted_object_without_a_number_is_refused_by_name():
    text = "drs([A,B],[[predicate(B,wait,A)-1/7,object(A,apple,countable,na,geq,na)-1/6]])"
    with pytest.raises(AceUnsupportedError, match="number"):
        ace_drs_to_formula(parse_ape_drs(text))
