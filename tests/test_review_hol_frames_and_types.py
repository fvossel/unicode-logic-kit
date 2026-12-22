r"""A frame can be a Scott–Lemmon spec on every higher-order route, and THF states every type.

``G(m,n,r,s)`` is the schema ``◇^m □^n p → □^r ◇^s p``. Its frames are those with

    ∀w u v (w –m→ u ∧ w –r→ v → ∃y (u –n→ y ∧ v –s→ y)),

where ``a –k→ b`` is a path of exactly ``k`` steps, so ``a = b`` for ``k = 0`` (Chellas 1980, ch. 3).
``docs/api.md`` says that a spec is accepted wherever the name of a frame is.
"""

import re
import subprocess

import pytest

from unicode_logic_kit.atp.vampire_entailment import _spawn_vampire
from unicode_logic_kit.fol.frames import UnsupportedFrameCondition
from unicode_logic_kit.fol.nodes import (
    Always, And, Atom, Box, Constant, Implies, Knows, Nominal, At, Not, Obligatory, Or, Quantifier,
    Until, Variable, Would,
)
from unicode_logic_kit.hol import to_thf_fol, to_thf_free
from unicode_logic_kit.fol.qml import to_thf_modal
from unicode_logic_kit.hol.intuitionistic import to_thf_intuitionistic
from unicode_logic_kit.hol.ho_modal import to_isabelle_ho_modal, to_thf_ho_modal
from unicode_logic_kit.hol.isabelle_conditional import to_thf_conditional
from unicode_logic_kit.hol.isabelle_modal import isabelle_modal_theory, modal_axiom_names
from unicode_logic_kit.hol.isabelle_relevant import to_thf_relevant
from unicode_logic_kit.hol.manyvalued import to_thf_k3lp
from unicode_logic_kit.hol.secondorder import to_thf_so
from unicode_logic_kit.hol.thf_modal import to_thf_modal_full
from unicode_logic_kit.hol.thirdorder import to_thf_to

p, q = Atom("p", []), Atom("q", [])
A = Constant("alice")
KNOWN = And(Box(p), Knows(A, p))
IMP, ALL, EX, CONJ = (rf"\<{name}>" for name in ("Longrightarrow", "And", "exists", "and"))


# --------------------------------------------------------------------------- #
# Scott–Lemmon specs
# --------------------------------------------------------------------------- #

# (m, n, r, s): the two premises and what y satisfies, for a relation written {R}
CONDITIONS = {
    # any two successors have a common successor
    "G(1,1,1,1)": ("{R} w u", "{R} w v", "{R} u y {and_} {R} v y"),
    # p → □◇p, symmetry: u is w, and v sees it
    "G(0,0,1,1)": ("w = u", "{R} w v", "u = y {and_} {R} v y"),
    # two steps to u; three steps from v through two worlds
    "G(2,0,1,3)": ("({EX}z0. {R} w z0 {and_} {R} z0 u)", "{R} w v",
                   "u = y {and_} ({EX}z1 z2. {R} v z1 {and_} {R} z1 z2 {and_} {R} z2 y)"),
}


def isabelle_condition(spec, relation, binder):
    parts = [part.format(R=relation, EX=EX, and_=CONJ) for part in CONDITIONS[spec]]
    return f"{ALL}{binder}. {parts[0]} {IMP} {parts[1]} {IMP} {EX}y. {parts[2]}"


@pytest.mark.parametrize("spec", sorted(CONDITIONS))
def test_a_spec_is_the_axiom_of_the_isabelle_theories(spec):
    unit = "geach_" + "_".join(re.findall(r"\d", spec))
    first = isabelle_modal_theory(KNOWN, frame=spec, systems={"epistemic": spec})
    for name, relation, binder in ((f"r_{unit}", "r", "(w::i) (u::i) (v::i)"),
                                   (f"rk_{unit}", "rk a", "(a::e) (w::i) (u::i) (v::i)")):
        assert (f'axiomatization where {name}: "{isabelle_condition(spec, relation, binder)}"'
                in first)
    third = to_isabelle_ho_modal(KNOWN, frame=spec, systems={"epistemic": spec})
    for name, relation, binder in (
            (f"R_{unit}", "R", "(w::world) (u::world) (v::world)"),
            (f"Rk_{unit}", "Rk a", "(a::i) (w::world) (u::world) (v::world)")):
        assert (f'axiomatization where {name}: "{isabelle_condition(spec, relation, binder)}"'
                in third)


def test_the_proof_uses_the_axiom_of_the_spec():
    # an axiomatization fact is in no default claset, so the runner names it
    assert modal_axiom_names(KNOWN, frame="G(1,1,1,1)", systems={"epistemic": "G(0,0,1,1)"}) == [
        "r_geach_1_1_1_1", "rk_geach_0_0_1_1"]


def test_a_spec_is_the_axiom_of_the_thf_problems():
    # symmetry of r, and convergence of rk for every agent
    third = to_thf_ho_modal(KNOWN, frame="G(0,0,1,1)", systems={"epistemic": "G(1,1,1,1)"})
    symmetric = ("( ! [W: mu, U: mu, V: mu] : ( ( ( W = U ) & ( r @ W @ V ) ) => "
                 "( ? [T: mu] : ( ( U = T ) & ( r @ V @ T ) ) ) ) )")
    convergent = ("( ! [A: $i, W: mu, U: mu, V: mu] : ( ( ( rk @ A @ W @ U ) & ( rk @ A @ W @ V ) ) => "
                  "( ? [T: mu] : ( ( rk @ A @ U @ T ) & ( rk @ A @ V @ T ) ) ) ) )")
    assert f"thf(frame_geach_0_0_1_1, axiom, {symmetric})." in third
    assert f"thf(rk_geach_1_1_1_1, axiom, {convergent})." in third
    first = to_thf_modal_full(KNOWN, frame="G(0,0,1,1)", systems={"epistemic": "G(1,1,1,1)"})
    assert f"thf(rk_geach_1_1_1_1, axiom, {convergent})." in first
    # the alethic axiom is the one of fol.qml.to_thf_modal, so the two problems stay the same text
    alethic = [line for line in first.splitlines() if line.startswith("thf(geach_0_0_1_1, axiom, ")]
    assert len(alethic) == 1
    assert "( W = U ) & ( r @ W @ V )" in alethic[0]
    assert "( U = T ) & ( r @ V @ T )" in alethic[0]


MODAL_WRITERS = [isabelle_modal_theory, to_isabelle_ho_modal, to_thf_ho_modal, to_thf_modal_full]


@pytest.mark.parametrize("write", MODAL_WRITERS)
def test_a_condition_without_an_axiom_per_agent_is_refused_by_name(write):
    # Löb's condition is a schema over propositions; there is none for a relation of an agent
    with pytest.raises(UnsupportedFrameCondition, match="loeb"):
        write(KNOWN, systems={"epistemic": "GL"})


@pytest.mark.parametrize("write", MODAL_WRITERS)
@pytest.mark.parametrize("option", [{"frame": "S9"}, {"systems": {"epistemic": "S9"}}])
def test_a_name_that_is_no_system_is_refused(write, option):
    with pytest.raises(ValueError, match="unknown (frame|system) 'S9'"):
        write(KNOWN, **option)


# --------------------------------------------------------------------------- #
# TH0: the type of a symbol is stated before the symbol is used
# --------------------------------------------------------------------------- #

x = Variable("x")
FAMILIES = And(Knows(A, p), And(Obligatory(p), And(Always(p), And(Until(p, q), At(Nominal("j"), p)))))
IDENTITY = Quantifier("∀", x, Implies(Atom("=", (x, A)), Box(Atom("=", (x, A)))))
PROBLEMS = {
    "first-order": lambda: to_thf_fol(Quantifier("∀", x, Implies(Atom("P", (x,)), Atom("P", (A,))))),
    "free": lambda: to_thf_free(Quantifier("∀", x, Atom("P", (x,)))),
    "second-order": lambda: to_thf_so(Quantifier("∀", x, Atom("P", (x,)))),
    "third-order": lambda: to_thf_to(Quantifier("∀", x, Atom("P", (x,)))),
    "many-valued": lambda: to_thf_k3lp(Or(p, Not(p))),
    "relevant": lambda: to_thf_relevant(Implies(p, Or(p, q))),
    "conditional": lambda: to_thf_conditional(Would(Would(p, q), Would(q, p))),
    "modal": lambda: to_thf_modal_full(FAMILIES, frame="S4", systems={"epistemic": "S5"}),
    "modal, varying": lambda: to_thf_modal_full(Quantifier("∀", x, Box(Atom("P", (x,)))), mode="varying"),
    "modal, identity": lambda: to_thf_modal_full(IDENTITY),
    "modal, Löb": lambda: to_thf_modal_full(Box(p), frame="GL"),
    "first-order modal": lambda: to_thf_modal(Quantifier("∀", x, Box(Atom("P", (x,)))), mode="varying"),
    "first-order modal, identity": lambda: to_thf_modal(IDENTITY),
    "intuitionistic": lambda: to_thf_intuitionistic(Implies(p, Or(p, q))),
    "third-order modal": lambda: to_thf_ho_modal(FAMILIES, frame="S4", systems={"epistemic": "S5"}),
    "third-order modal, identity": lambda: to_thf_ho_modal(IDENTITY),
}


@pytest.mark.parametrize("problem", sorted(PROBLEMS))
def test_every_symbol_has_its_type_before_its_first_use(problem):
    declared = set()
    for line in PROBLEMS[problem]().splitlines():
        unit = re.fullmatch(r"thf\((\w+), (\w+), (.*)\)\.", line)
        if unit is None:
            assert not line or line.startswith("%"), line
            continue
        if unit[2] == "type":
            symbol, kind = re.match(r"\( *(\w+) : (.*)", unit[3]).groups()
            assert symbol not in declared
            assert set(re.findall(r"(?<![$\w])[a-z]\w*", kind)) <= declared
            declared.add(symbol)
        else:
            assert set(re.findall(r"(?<![$\w])[a-z]\w*", unit[3])) <= declared, unit[1]


def test_the_type_of_a_macro_is_the_type_of_its_definition():
    text = to_thf_modal_full(Box(p))
    # □ maps a proposition to a proposition; validity maps one to a truth value; a quantifier takes a
    # family of propositions over the individuals
    for symbol, kind in (("mbox", "( mu > $o ) > mu > $o"), ("mvalid", "( mu > $o ) > $o"),
                         ("mimplies", "( mu > $o ) > ( mu > $o ) > mu > $o"),
                         ("mforall", "( $i > mu > $o ) > mu > $o"),
                         ("mknows", "$i > ( mu > $o ) > mu > $o")):
        assert f"thf({symbol}_decl, type, ( {symbol} : ( {kind} ) ))." in text


def _wsl_vampire_ok() -> bool:
    try:
        result = subprocess.run(["wsl.exe", "vampire", "--version"],
                                capture_output=True, text=True, timeout=20)
        return result.returncode == 0 and "Vampire" in result.stdout
    except Exception:  # noqa: BLE001 - any failure means "not available"
        return False


@pytest.mark.skipif(not _wsl_vampire_ok(), reason="no Vampire reachable via 'wsl vampire'")
@pytest.mark.parametrize("problem", ["modal", "modal, varying", "modal, identity", "modal, Löb",
                                     "first-order modal", "first-order modal, identity", "intuitionistic"])
def test_vampire_reads_the_modal_problems(problem):
    # Reading only, in one second. Without the types Vampire answers "User error: Cannot create equality
    # between terms of different types" at the first definition.
    out, _timed_out = _spawn_vampire(PROBLEMS[problem](), "vampire", timeout=30, use_wsl=True,
                                     extra_args=("-t", "1"))
    assert "User error" not in out and "exception" not in out, out[-1000:]
    assert "Termination reason" in out
