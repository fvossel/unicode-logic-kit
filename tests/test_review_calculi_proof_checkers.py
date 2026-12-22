"""What the proof checkers (Fitch, LK, LJ) certify and what they must not."""

import pytest

from unicode_logic_kit import MSFLParser, Proof, Subproof, find_fitch_proof, line, premise
from unicode_logic_kit.atp.fitch import (
    FALSUM, Justification, Line, assume, flag, verify_proof,
)
from unicode_logic_kit.atp.lj import check_lj_proof, verify_lj_proof
from unicode_logic_kit.atp.sequent import (
    Comprehension, Derivation, Sequent, axiom, derive, sequent, verify_sequent_proof,
)
from unicode_logic_kit.fol._ho_nodes import PredicateTerm
from unicode_logic_kit.fol.nodes import (
    And, Atom, Believes, Box, Constant, Contrast, Count, Implies, Knows, Not, Number,
    Quantifier, SecondOrderQuantifier as SO, SortedQuantifier, Variable,
)

parse = MSFLParser().parse
a, b = Constant("alice"), Constant("bob")
e, x, y, z = (Variable(n) for n in "exyz")
P0, Q0 = Atom("P", ()), Atom("Q", ())


def P(t):
    return Atom("P", (t,))


def all_(v, body):
    return Quantifier("∀", v, body)


def some(v, body):
    return Quantifier("∃", v, body)


# ---------------------------------------------------------------------------
# The head of an eigenvariable box is a scope marker
# ---------------------------------------------------------------------------

def _box(head_formula, first, flagged=e):
    """⊢ ∀x P(x) from a box whose Flag head holds ``head_formula``."""
    return Proof(steps=(
        Subproof(assumption=Line(1, head_formula, Justification("Flag")), flag=flagged,
                 body=(first,)),
        line(3, all_(x, P(x)), "∀I", (1, 2))))


# ∀x P(x) is false with P empty, so no proof without premises may end in it.
@pytest.mark.parametrize("proof", [
    _box(P(e), line(2, P(e), "Reit", 1)),
    _box(FALSUM, line(2, P(e), "⊥E", 1)),
    _box(And(P(e), Q0), line(2, P(e), "∧E", 1)),
    _box(all_(x, P(x)), line(2, P(e), "∀E", 1, extra=(e,))),
    _box(y, line(2, P(e), "Reit", 1)),              # another variable than the flagged one
    _box(e, line(2, P(e), "Reit", 1), flagged=None),
], ids=["the goal", "falsum", "a conjunction", "a universal", "another variable", "no flag"])
def test_a_flag_head_that_holds_a_hypothesis_is_no_box(proof):
    result = verify_proof(proof)
    assert not result.ok
    assert result.error_line == 1
    assert "exactly the eigenvariable" in result.error


def test_no_rule_may_cite_the_flag_line():
    proof = Proof(steps=(Subproof(assumption=flag(1, e), flag=e,
                                  body=(line(2, e, "Reit", 1),)),
                         line(3, Atom("$true", ()), "⊤I")))
    result = verify_proof(proof)
    assert not result.ok and result.error_line == 2
    assert "states no formula" in result.error


def test_the_proper_eigenvariable_box_is_still_accepted():
    """∀x P(x) ⊢ ∀y P(y): instantiate at e inside the box, generalise outside."""
    proof = Proof((premise(1, all_(x, P(x))),),
                  (Subproof(assumption=flag(2, e), flag=e,
                            body=(line(3, P(e), "∀E", 1, extra=(e,)),)),
                   line(4, all_(y, P(y)), "∀I", (2, 3))))
    assert verify_proof(proof).ok


def test_a_premise_is_tagged_as_a_premise():
    proof = Proof((Line(1, P0, Justification("Flag")),), (line(2, P0, "Reit", 1),))
    assert not verify_proof(proof).ok


# ---------------------------------------------------------------------------
# An instance A[x:=t] is defined up to the names of bound variables
# ---------------------------------------------------------------------------

def R(s, t):
    return Atom("R", (s, t))


SERIAL = all_(x, some(y, R(x, y)))      # t = y forces the inner binder to be renamed


@pytest.mark.parametrize("name", ["z", "w", "y1", "y0"])
def test_every_checker_accepts_any_name_for_a_renamed_inner_binder(name):
    v = Variable(name)
    inst = some(v, R(y, v))
    tree = derive(sequent([SERIAL], [inst]), "∀L", axiom(sequent([inst], [inst])), extra=(y,))
    assert verify_sequent_proof(tree).ok
    assert check_lj_proof(tree)
    fitch = Proof((premise(1, SERIAL),), (line(2, inst, "∀E", 1, extra=(y,)),))
    assert verify_proof(fitch).ok


def test_the_other_quantifier_rules_compare_up_to_bound_names_too():
    inst = some(z, R(y, z))
    # ∃R / ∃I: from ∃z R(y,z) infer ∃x∃y R(x,y) with the witness y
    goal = some(x, some(y, R(x, y)))
    tree = derive(sequent([inst], [goal]), "∃R", axiom(sequent([inst], [inst])), extra=(y,))
    assert verify_sequent_proof(tree).ok and check_lj_proof(tree)
    assert verify_proof(Proof((premise(1, inst),),
                              (line(2, goal, "∃I", 1, extra=(y,)),))).ok
    # ∃L / ∃E: the eigenvariable is y, the inner binder y becomes z
    tree = derive(sequent([goal], [goal]), "∃L",
                  derive(sequent([inst], [goal]), "∃R",
                         axiom(sequent([inst], [inst])), extra=(y,)),
                  extra=(y,))
    assert verify_sequent_proof(tree).ok and check_lj_proof(tree)
    box = Subproof(assumption=assume(2, inst), flag=y,
                   body=(line(3, goal, "∃I", 2, extra=(y,)),))
    assert verify_proof(Proof((premise(1, goal),), (box, line(4, goal, "∃E", 1, (2, 3))))).ok
    # ∀R / ∀I: from the box over y
    tree = derive(sequent([SERIAL], [SERIAL]), "∀R",
                  derive(sequent([SERIAL], [inst]), "∀L",
                         axiom(sequent([inst], [inst])), extra=(y,)),
                  extra=(y,))
    assert verify_sequent_proof(tree).ok and check_lj_proof(tree)
    box = Subproof(assumption=flag(2, y), flag=y,
                   body=(line(3, inst, "∀E", 1, extra=(y,)),))
    assert verify_proof(Proof((premise(1, SERIAL),), (box, line(4, SERIAL, "∀I", (2, 3))))).ok


@pytest.mark.parametrize("wrong", [
    some(z, R(z, z)),               # the instantiation term was captured
    some(z, R(x, z)),               # nothing was instantiated
    some(y, R(y, y)),               # captured, with the original name
    all_(z, R(y, z)),               # another quantifier
], ids=lambda f: f.to_unicode_str())
def test_a_formula_that_is_no_instance_is_still_rejected(wrong):
    tree = derive(sequent([SERIAL], [wrong]), "∀L", axiom(sequent([wrong], [wrong])), extra=(y,))
    assert not verify_sequent_proof(tree).ok
    assert not check_lj_proof(tree)
    assert not verify_proof(Proof((premise(1, SERIAL),),
                                  (line(2, wrong, "∀E", 1, extra=(y,)),))).ok


def test_a_bound_predicate_name_is_no_part_of_an_instance_either():
    """∀X ∃Y (X ↔ Y) at X := Y: the inner Y has to be renamed, to any fresh name."""
    X, Y = Atom("X", ()), Atom("Y", ())
    hyp = SO("∀", "X", 0, SO("∃", "Y", 0, Implies(X, Y)))
    inst = SO("∃", "Z", 0, Implies(Y, Atom("Z", ())))
    tree = derive(sequent([hyp], [inst]), "∀²L", axiom(sequent([inst], [inst])),
                  extra=(Comprehension((), Y),))
    assert verify_sequent_proof(tree).ok
    captured = SO("∃", "Y", 0, Implies(Y, Y))
    tree = derive(sequent([hyp], [captured]), "∀²L", axiom(sequent([captured], [captured])),
                  extra=(Comprehension((), Y),))
    assert not verify_sequent_proof(tree).ok


# ---------------------------------------------------------------------------
# A predicate eigenvariable stands for an arbitrary relation
# ---------------------------------------------------------------------------

EQ, NEQ, LESS = Atom("=", (a, b)), Atom("≠", (a, b)), Atom("<", (a, b))
TRUE, FALSE = Atom("$true", ()), Atom("$false", ())
ANY0, ANY2 = Atom("X", ()), Atom("X", (a, b))


# ∀X X is false at X := false and ∃X X is true at X := true; ∀X X(alice, bob) is false at the
# empty relation, whatever holds between alice and bob.
@pytest.mark.parametrize("name, tree", [
    ("$true", derive(sequent([], [SO("∀", "X", 0, ANY0)]), "∀²R", axiom(sequent([], [TRUE])),
                     extra=("$true",))),
    ("⊤", derive(sequent([], [SO("∀", "X", 0, ANY0)]), "∀²R",
                 axiom(sequent([], [Atom("⊤", ())])), extra=("⊤",))),
    ("$false", derive(sequent([SO("∃", "X", 0, ANY0)], []), "∃²L", axiom(sequent([FALSE], [])),
                      extra=("$false",))),
    ("=", derive(sequent([EQ], [SO("∀", "X", 2, ANY2)]), "∀²R", axiom(sequent([EQ], [EQ])),
                 extra=("=",))),
    ("≠", derive(sequent([NEQ], [SO("∀", "X", 2, ANY2)]), "∀²R", axiom(sequent([NEQ], [NEQ])),
                 extra=("≠",))),
    ("<", derive(sequent([], [SO("∀", "X", 2, Implies(ANY2, ANY2))]), "∀²R",
                 derive(sequent([], [Implies(LESS, LESS)]), "→R",
                        axiom(sequent([LESS], [LESS]))), extra=("<",))),
])
def test_a_symbol_with_a_fixed_meaning_is_no_predicate_eigenvariable(name, tree):
    result = verify_sequent_proof(tree)
    assert not result.ok
    assert "fixed meaning" in result.error and name in result.error


def test_identity_cannot_be_the_bound_predicate_variable():
    """∃'=' (alice = bob) would let ∃²R read the identity atom as a variable."""
    goal = SO("∃", "=", 2, EQ)
    tree = derive(sequent([EQ], [goal]), "∃²R", axiom(sequent([EQ], [EQ])),
                  extra=(Comprehension((x, y), Atom("S", (x, y))),))
    assert not verify_sequent_proof(tree).ok


def test_an_ordinary_predicate_eigenvariable_is_accepted():
    goal = SO("∀", "X", 1, Implies(Atom("X", (a,)), Atom("X", (a,))))
    ya = Atom("Y", (a,))
    tree = derive(sequent([], [goal]), "∀²R",
                  derive(sequent([], [Implies(ya, ya)]), "→R", axiom(sequent([ya], [ya]))),
                  extra=("Y",))
    assert verify_sequent_proof(tree).ok


# ---------------------------------------------------------------------------
# A predicate variable in argument position is an occurrence like any other
# ---------------------------------------------------------------------------

def positive(name):
    return Atom("Positive", (PredicateTerm(name),))


def test_a_property_in_argument_position_counts_as_free():
    """Positive(X) ⊢ ∀X Positive(X) fails when some property is positive and another is not."""
    goal = SO("∀", "X", 1, positive("X"))
    for eigen in ("X", "Z"):
        tree = derive(sequent([positive("X")], [goal]), "∀²R",
                      axiom(sequent([positive("X")], [positive("X")])), extra=(eigen,))
        assert not verify_sequent_proof(tree).ok


def test_instantiation_reaches_the_argument_position():
    """∀X (X(alice) → Positive(X)) at X := λx.Q(x) is Q(alice) → Positive(Q), in both places."""
    hyp = SO("∀", "X", 1, Implies(Atom("X", (a,)), positive("X")))
    name = Comprehension((x,), Atom("Q", (x,)))

    def step(instance, comp):
        return verify_sequent_proof(derive(sequent([hyp], [instance]), "∀²L",
                                           axiom(sequent([instance], [instance])), extra=(comp,)))

    assert step(Implies(Atom("Q", (a,)), positive("Q")), name).ok
    assert not step(Implies(Atom("Q", (a,)), positive("X")), name).ok       # one place only
    # ¬Q is no predicate name, so it cannot stand in the slot of Positive
    negated = Comprehension((x,), Not(Atom("Q", (x,))))
    refused = step(Implies(Not(Atom("Q", (a,))), positive("Q")), negated)
    assert not refused.ok and "argument position" in refused.error


def test_the_universal_over_properties_is_provable_with_a_fresh_name():
    """⊢ ∀X (Positive(X) → Positive(X)) with the eigenvariable Z."""
    goal = SO("∀", "X", 1, Implies(positive("X"), positive("X")))
    tree = derive(sequent([], [goal]), "∀²R",
                  derive(sequent([], [Implies(positive("Z"), positive("Z"))]), "→R",
                         axiom(sequent([positive("Z")], [positive("Z")]))), extra=("Z",))
    assert verify_sequent_proof(tree).ok


def test_a_sort_name_is_not_free_for_an_eigenvariable():
    """The sort Human is the unary predicate Human in every first-order reading, so with
    Human := Y the step would generalise over the sort of its own hypothesis."""
    hyp = SortedQuantifier("∀", x, "Human", P(x))
    goal = SO("∀", "X", 1, Implies(Atom("X", (a,)), P(a)))
    human = Atom("Human", (a,))
    tree = derive(sequent([hyp, Implies(human, P(a))], [goal]), "∀²R",
                  axiom(sequent([hyp, Implies(human, P(a))], [Implies(human, P(a))])),
                  extra=("Human",))
    result = verify_sequent_proof(tree)
    assert not result.ok and "Human" in result.error


# ---------------------------------------------------------------------------
# A checker answers with a result, whatever it is given
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("bad", [
    sequent([P0], [P0]), None, P0, "Ax",
], ids=["bare sequent", "None", "formula", "text"])
@pytest.mark.parametrize("verify", [verify_sequent_proof, verify_lj_proof])
def test_a_tree_with_a_wrong_node_is_reported_at_every_depth(verify, bad):
    message = f"expected a Derivation, got {type(bad).__name__}"
    two = sequent([P0, P0], [P0])
    for tree in (bad, Derivation(two, "WL", (bad,)),
                 Derivation(two, "Cut", (axiom(two), Derivation(two, "WL", (bad,))))):
        result = verify(tree)
        assert (result.ok, result.error_rule, result.error) == (False, "?", message)


@pytest.mark.parametrize("verify", [verify_sequent_proof, verify_lj_proof])
def test_a_conclusion_that_is_no_sequent_of_formulas_is_reported(verify):
    assert "expected a Sequent" in verify(Derivation(P0, "Ax")).error
    assert "expected a formula" in verify(Derivation(Sequent(("P",), (P0,)), "Ax")).error


@pytest.mark.parametrize("logic", ["K3", "LP"])
@pytest.mark.parametrize("formula", [
    all_(x, P(x)),
    Count("ge", Number(1), x, P(x)),
    SO("∀", "X", 1, Atom("X", (a,))),
    Contrast(P0, Q0),
    parse("|{x : P(x)}| ≥ 1"),
    Box(P0),
], ids=["∀", "∃≥1", "∀²", "but", "cardinality", "□"])
def test_a_formula_outside_the_many_valued_fragment_is_an_uncertified_line(logic, formula):
    proof = Proof((premise(1, formula),), (line(2, formula, "Reit", 1),), logic)
    result = verify_proof(proof)
    assert not result.ok and result.error_line == 2 and logic in result.error


def test_an_oracle_that_does_not_read_the_formula_leaves_the_step_uncertified():
    """=E asks Z3, which has no □; every other rule is a comparison of trees."""
    eq = premise(1, Atom("=", (a, b)))
    result = verify_proof(Proof((eq, premise(2, Box(P(a)))), (line(3, Box(P(b)), "=E", 1, 2),)))
    assert not result.ok and result.error_line == 3 and "cannot be certified" in result.error


def test_a_formula_nested_beyond_the_recursion_limit_is_a_result():
    deep = P0
    for _ in range(5000):
        deep = Not(deep)
    fitch = verify_proof(Proof((premise(1, deep),), (line(2, deep, "Reit", 1),)))
    assert not fitch.ok and "recursion limit" in fitch.error
    for verify in (verify_sequent_proof, verify_lj_proof):
        result = verify(axiom(sequent([deep], [deep])))
        assert not result.ok and "recursion limit" in result.error


# ---------------------------------------------------------------------------
# One obligation: two agents printed alike
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("op", [Knows, Believes])
@pytest.mark.parametrize("one, other", [
    (Constant("x"), Variable("x")), (Constant("1"), Number(1)),
], ids=["constant/variable", "constant/numeral"])
def test_two_agents_of_one_name_in_two_formulas_are_refused(op, one, other):
    """K_c P does not give K_v P: let c see only w and v also see a world without P."""
    proof = Proof((premise(1, op(one, P0)),), (line(2, op(other, P0), "Modal", 1),), "K")
    result = verify_proof(proof)
    assert not result.ok and "two different agents" in result.error
    # the same agent twice stays certified
    same = Proof((premise(1, op(one, P0)),), (line(2, op(one, P0), "Modal", 1),), "K")
    assert verify_proof(same).ok


# ---------------------------------------------------------------------------
# LaTeX
# ---------------------------------------------------------------------------

def _justification(text, number):
    row = next(r for r in text.splitlines() if r.startswith(f"{number} & "))
    return row.rsplit(" & ", 1)[1]


def test_the_justification_column_writes_a_term_like_the_formula_column():
    text = find_fitch_proof([parse("∀x P(x)")], parse("P(new_york)")).to_latex_fitch()
    assert _justification(text, 2) == r"\text{$\forall$E 1 [$new\_york$]} \\"


def test_a_rule_tag_is_escaped_and_the_truth_glyph_has_a_macro():
    proof = Proof(steps=(line(1, TRUE, "⊤I"), line(2, TRUE, "my_rule", 1)))
    text = proof.to_latex_fitch()
    assert _justification(text, 1) == r"\text{$\top$I} \\"
    assert _justification(text, 2) == r"\text{my\_rule 1} \\"


def test_the_eigenvariables_of_the_search_are_escaped():
    text = find_fitch_proof([parse("∀x (P(x) ∧ Q(x))")], parse("∀y P(y)")).to_latex_fitch()
    assert "_e0" in text.replace(r"\_", "_")
    assert not any(ch == "_" and text[i - 1] != "\\" for i, ch in enumerate(text))
