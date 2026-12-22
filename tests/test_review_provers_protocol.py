"""The contract every prover backend keeps: what it reads, what it is asked, and how its tool is run.

No external prover is needed: where a run of one is in question, ``subprocess.run`` is replaced.
"""

import dataclasses
import shlex
import subprocess

import pytest

from unicode_logic_kit import MSFLParser, api
from unicode_logic_kit.atp import (
    eprover_backend, nanocop_backend, protocol, twee_entailment, vampire_entailment,
)
from unicode_logic_kit.atp._process import run_tool, to_wsl_path, wsl_command
from unicode_logic_kit.atp.incremental import IncrementalSession
from unicode_logic_kit.atp.nanocop_backend import to_nanocop
from unicode_logic_kit.atp.portfolio import portfolio_prove
from unicode_logic_kit.atp.protocol import (
    declared_options, get_backend, run_backend, z3_relevant_premises,
)
from unicode_logic_kit.atp.z3_arith import is_valid_arith
from unicode_logic_kit.atp.z3_equivalence import formulas_are_equivalent
from unicode_logic_kit.atp.z3_models import is_valid
from unicode_logic_kit.eval.batch import batch_decide
from unicode_logic_kit.fol._fol_nodes import NODE_CLASSES
from unicode_logic_kit.fol.nodes import (
    And, Atom, Box, Constant, Contrast, Function, Iff, Implies, Not, Number, Quantifier, Variable, WeakDisjunction,
)
from unicode_logic_kit.hol import isabelle_runner

X, A, B = Variable("x"), Constant("a"), Constant("b")
P, Q, PX = Atom("P", [A]), Atom("Q", [A]), Atom("P", [X])
p, q = Atom("p", []), Atom("q", [])


# --- a node outside the fragment is an answer, not an exception ------------------------------------

def _sample(name):
    """A small formula that holds a node of the class ``name``."""
    cls = NODE_CLASSES[name]
    special = {
        "Atom": lambda: P,
        "Variable": lambda: Quantifier("∀", X, PX),
        "Constant": lambda: P,
        "Number": lambda: Atom("P", [Number(1)]),
        "Function": lambda: Atom("P", [Function("f", [A])]),
        "Measure": lambda: Atom("P", [cls(A, B)]),
        "SortedConstant": lambda: Atom("P", [cls("a", "S")]),
        "LambdaVar": lambda: Atom("P", [cls("z")]),
        "PredicateTerm": lambda: Atom("P", [cls("Q")]),
        "Lambda": lambda: NODE_CLASSES["Application"](cls(NODE_CLASSES["LambdaVar"]("z"), P), A),
        "Application": lambda: cls(NODE_CLASSES["LambdaVar"]("z"), A),
        "Cardinality": lambda: Atom("≥", [cls(X, PX), Number(1)]),
        "SortedCardinality": lambda: Atom("≥", [cls(X, "S", PX), Number(1)]),
        "Quantifier": lambda: cls("∀", X, PX),
        "SortedQuantifier": lambda: cls("∀", X, "S", PX),
        "Count": lambda: cls("ge", Number(1), X, PX),
        "SortedCount": lambda: cls("ge", Number(1), X, "S", PX),
        "SecondOrderQuantifier": lambda: cls("∀", "P", 1, P),
        "SlashedExists": lambda: Quantifier("∀", Variable("y"), cls(X, ("y",), PX)),
        "Dependence": lambda: Quantifier("∀", X, cls((X, A))),
        "Nominal": lambda: cls("i"),
        "At": lambda: cls(NODE_CLASSES["Nominal"]("i"), P),
        "Down": lambda: cls(NODE_CLASSES["Nominal"]("i"), NODE_CLASSES["Nominal"]("i")),
    }
    if name in special:
        return special[name]()
    values = {"formula": P, "left": P, "right": Q, "announcement": Q, "agent": A, "group": (A, B)}
    return cls(**{field.name: values[field.name] for field in dataclasses.fields(cls)})


@pytest.mark.parametrize("name", sorted(NODE_CLASSES))
def test_no_in_house_backend_raises_or_fails_on_any_node_of_the_kit(name):
    """``decide()`` answers for every formula there is: proved, refuted, or unknown with the reason."""
    formula = _sample(name)
    for backend in ("z3", "tableau", "resolution", "modelfinder", "modal-tableau", "qml", "intuitionistic"):
        for goal in (formula, Not(formula)):
            verdict = run_backend(backend, goal, timeout=300)
            assert verdict.status in ("proved", "refuted", "unknown"), (backend, verdict)


@pytest.mark.parametrize("formula", [
    MSFLParser(second_order=True).parse("∀P ∃x P(x)"),
    WeakDisjunction(p, Not(p)),
    _sample("Dependence"),
    _sample("Tensor"),
], ids=["second-order", "fuzzy", "dependence", "linear"])
def test_the_default_chain_answers_unknown_and_lists_the_refusals(formula):
    # All four members of the chain are classical first-order routes, so none of them has a rule here.
    verdict = api.prove(formula, logic="fol")
    assert (verdict.status, verdict.backend) == ("unknown", "chain")
    for member in ("z3", "tableau", "resolution", "modelfinder"):
        assert f"{member}:unknown/unsupported" in verdict.detail


def test_one_formula_outside_the_fragment_does_not_end_a_batch():
    second_order = MSFLParser(second_order=True).parse("∀P ∃x P(x)")
    results = batch_decide([{"id": "a", "formula": Implies(p, p)}, {"id": "b", "formula": second_order}], jobs=1)
    assert {r["id"]: r["verdict"]["status"] for r in results} == {"a": "proved", "b": "unknown"}


def test_a_contrast_is_refuted_as_the_conjunction_it_is():
    # p Ⓒ q says p ∧ q, which the valuation with p false makes false.
    assert run_backend("modelfinder", Contrast(p, q)).status == "refuted"
    assert run_backend("modelfinder", Implies(p, q), [Contrast(p, q)]).status == "unknown"
    # 1 < 2 and 2 < 3 are both true of the numbers; 3 < 2 is not.
    less = lambda a, b: Atom("<", [Number(a), Number(b)])      # noqa: E731
    assert is_valid_arith(Contrast(less(1, 2), less(2, 3))) is True
    assert is_valid_arith(Contrast(less(1, 2), less(3, 2))) is False


# --- a deeply nested formula ------------------------------------------------------------------------

def _conjunction(size):
    formula = Atom("p0", [])
    for i in range(1, size):
        formula = And(formula, Atom(f"p{i}", []))
    return formula


def test_every_entry_point_reads_a_conjunction_of_1500_atoms():
    # (p0 ∧ p1 ∧ ... ∧ p1499) → p0 is a tautology, nested 1500 levels deep.
    deep, first = _conjunction(1500), Atom("p0", [])
    goal = Implies(deep, first)
    assert run_backend("z3", goal).status == "proved"
    assert portfolio_prove(goal, backends=["z3", "tableau"], jobs=1).status == "proved"
    assert IncrementalSession().decide(goal).status == "proved"
    assert IncrementalSession([deep]).decide(first).status == "proved"
    assert z3_relevant_premises(first, [q, deep]) == (1,)        # q says nothing about p0
    assert is_valid(goal)
    assert formulas_are_equivalent(deep, And(deep, first))       # p0 is one of the conjuncts already


def test_the_worker_processes_of_a_portfolio_read_it_too():
    formula = p
    for _ in range(600):
        formula = Not(formula)
    # an even number of negations of p follows from p
    assert portfolio_prove(formula, [p], backends=["z3", "tableau"], jobs=2).status == "proved"


# --- agreement --------------------------------------------------------------------------------------

@pytest.mark.parametrize("ask", [api.prove, lambda f, **o: portfolio_prove(f, jobs=1, **o)], ids=["prove", "portfolio"])
def test_a_backend_does_not_agree_with_itself(ask):
    with pytest.raises(ValueError, match="more than once"):
        ask(Implies(p, p), backends=["z3", "z3"], require_agreement=2)
    assert ask(Implies(p, p), backends=["z3", "tableau"], require_agreement=2).agreement == ("z3", "tableau")


# --- options ----------------------------------------------------------------------------------------

def test_no_backend_offers_a_label_it_does_not_decide_in():
    # 1 + 1 = 2 is true in arithmetic; no backend evaluates it under a label "arith", so none lists the label.
    assert [n for n, b in protocol._REGISTRY.items() if "arith" in b.logics] == []
    one_and_one = Atom("=", [Function("+", [Number(1), Number(1)]), Number(2)])
    with pytest.raises(ValueError, match="arith"):
        api.prove(one_and_one, logic="arith", backends=["eprover"])


def test_no_option_is_shadowed_by_an_argument_of_the_dispatchers():
    own = {"logic", "backends", "timeout", "require_agreement", "relevant_premises", "signature", "jobs"}
    for name in protocol._REGISTRY:
        assert not (declared_options(get_backend(name)) or set()) & own, name


def test_an_option_a_backend_does_not_read_is_refused_by_a_direct_run_too():
    with pytest.raises(ValueError, match="'frame'"):
        run_backend("z3", p, frame="S4")
    with pytest.raises(ValueError, match="no_such_option"):
        get_backend("hets").check_consistency([p], url="http://localhost:1", no_such_option=1)


def test_the_consistency_check_hands_the_named_translation_to_hets(monkeypatch):
    from unicode_logic_kit import hets

    asked = []

    class Client:
        def __init__(self, url, timeout=None):
            pass

        def upload(self, text, name):
            return "iri"

        def consistency_check(self, iri, node, **options):
            asked.append(options)
            return [{"result": "Consistent"}]

    monkeypatch.setattr(hets, "HetsClient", Client)
    for options in ({"translation": "CASL2SoftFOL"}, {}):
        assert get_backend("hets").check_consistency([p], url="http://fake", **options)["consistent"] is True
    assert asked[0]["translation"] == "CASL2SoftFOL" and "translation" not in asked[1]


def test_a_qml_run_that_used_up_its_limit_is_a_timeout(monkeypatch):
    import time

    from unicode_logic_kit.fol import qml

    def slow(formula, timeout, **options):
        time.sleep(timeout / 1000)
        return False

    monkeypatch.setattr(qml, "qml_is_valid", slow)
    assert run_backend("qml", Box(p), timeout=30).reason == "timeout"
    monkeypatch.setattr(qml, "qml_is_valid", lambda formula, timeout, **options: False)
    assert run_backend("qml", Box(p), timeout=30000).reason == "incomplete"


@pytest.mark.parametrize("goal, runner", [(Implies(p, p), "isabelle_decide_fol"), (Implies(Box(p), p), "isabelle_decide_modal")])
def test_the_limit_of_the_call_is_the_limit_of_the_isabelle_sessions(monkeypatch, goal, runner):
    limits = []

    class Unknown:
        status, infra_error, method, countermodel = "unknown", None, None, None

    def record(formula, prove_timeout, refute_timeout, **options):
        limits.append((prove_timeout, refute_timeout))
        return Unknown()

    monkeypatch.setattr(isabelle_runner, runner, record)
    isabelle = get_backend("isabelle")
    isabelle.decide(goal, timeout=1500)                           # 1.5 s, in whole seconds: 2
    isabelle.decide(goal, timeout=600000)
    isabelle.decide(goal, timeout=600000, prove_timeout=7)        # the call's own value wins
    assert limits == [(2, 2), (600, 600), (7, 600)]


# --- external programs ------------------------------------------------------------------------------

class _Recorder:
    """``subprocess.run`` that notes how it was called and answers ``output``."""

    def __init__(self, output=b"", error=None):
        self.output, self.error, self.calls = output, error, []

    def __call__(self, command, **options):
        self.calls.append((list(command), options))
        if self.error is not None:
            raise self.error
        return subprocess.CompletedProcess(command, 0, stdout=self.output, stderr=b"")


def test_a_tool_reads_nothing_of_the_callers_input_and_its_output_is_utf_8(monkeypatch):
    fake = _Recorder("Ágnes \N{EN DASH} ".encode("utf-8") + b"\xff")
    monkeypatch.setattr(subprocess, "run", fake)
    assert run_tool(["tool"], timeout=1).stdout == "Ágnes – \ufffd"
    options = fake.calls[0][1]
    assert options["stdin"] is subprocess.DEVNULL
    assert (options["encoding"], options["errors"]) == ("utf-8", "replace")
    run_tool(["tool"], timeout=1, input="text")
    assert fake.calls[1][1]["input"] == "text" and "stdin" not in fake.calls[1][1]


def test_no_module_of_the_package_starts_a_program_on_its_own():
    import pathlib

    folder = pathlib.Path(protocol.__file__).parent
    starting = [f.name for f in folder.glob("*.py")
                if "subprocess.run(" in f.read_text(encoding="utf-8") or "Popen(" in f.read_text(encoding="utf-8")]
    assert starting == ["_process.py"]


@pytest.fixture
def nothing_installed(monkeypatch):
    for variable in ("UFK_EPROVER_CMD", "UFK_ZIPPERPOSITION_CMD", "UFK_NANOCOP_CMD"):
        monkeypatch.delenv(variable, raising=False)
    for module in (protocol, eprover_backend, nanocop_backend):
        monkeypatch.setattr(module.shutil, "which", lambda name: None)
    monkeypatch.setattr(protocol, "_WSL_BINARY_CACHE", {})


@pytest.mark.parametrize("name", ["eprover", "zipperposition", "nanocop"])
def test_a_probe_that_timed_out_is_no_answer_and_one_that_ended_is(monkeypatch, nothing_installed, name):
    monkeypatch.setattr(subprocess, "run", _Recorder(error=subprocess.TimeoutExpired(["wsl.exe"], 10)))
    assert get_backend(name).available() is False
    found = _Recorder(b"/usr/bin/tool\n")
    monkeypatch.setattr(subprocess, "run", found)
    assert get_backend(name).available() is True                  # WSL was only slow to start
    assert get_backend(name).available() is True
    assert len(found.calls) == 1 and found.calls[0][1]["stdin"] is subprocess.DEVNULL


def test_vampire_is_told_the_budget_of_the_call(monkeypatch):
    # Vampire's own default is 60 s; a call with ten minutes must not end there.
    fake = _Recorder(b"% SZS status Theorem for x\n")
    monkeypatch.setattr(subprocess, "run", fake)
    vampire_entailment._run_vampire("fof(a, conjecture, p).", "vampire", timeout=600)
    command = fake.calls[0][0]
    assert command[command.index("--time_limit") + 1] == "600"
    vampire_entailment._spawn_vampire("fof(a, conjecture, p).", "vampire", timeout=30, extra_args=("-t", "5"))
    assert "--time_limit" not in fake.calls[1][0]                 # a limit the caller gives is the only one


# --- nanoCoP-M --------------------------------------------------------------------------------------

@pytest.mark.parametrize("formula, text", [
    (Atom("P", [Constant("_a")]), "p('_a')"),                    # bare, a Prolog variable
    (Atom("P", [Constant("a-b")]), "p('a-b')"),                  # bare, the term a - b
    (Atom("P", [Constant("2x")]), "p('2x')"),                    # bare, a syntax error
    (Atom("P", [Constant("New York")]), "p('New York')"),
    (Atom("P", [Constant("it's")]), "p('it\\'s')"),
    (Atom("P", [Function("Größe", [A])]), "p('Größe'(a))"),
    (Atom("Größer", [A]), "'größer'(a)"),
    (Atom("Has part", []), "'has part'"),
    (Quantifier("∀", Variable("变"), Atom("P", [Variable("变")])), "(all V1: p(V1))"),
])
def test_every_name_is_one_prolog_token_of_its_kind(formula, text):
    assert to_nanocop(formula) == f"f( {text} ).\n"


def test_two_variables_stay_two_and_a_name_of_an_operator_is_refused():
    both = Quantifier("∀", X, Quantifier("∀", Variable("X"), Iff(PX, Atom("P", [Variable("X")]))))
    assert to_nanocop(both) == "f( (all X: (all V1: (p(X) <=> p(V1)))) ).\n"
    # all(a) and '*'(a) are the terms all a and * a, a quantifier and a diamond to nanoCoP-M
    for name in ("All", "*", "#", "~"):
        with pytest.raises(NotImplementedError, match="operator"):
            to_nanocop(Atom(name, [A]))
    with pytest.raises(NotImplementedError, match="equality"):
        to_nanocop(Atom("≠", [A, B]))


@pytest.fixture
def script(monkeypatch):
    """A wrapper script configured for S4 with varying domains that calls everything a theorem."""
    monkeypatch.setattr(nanocop_backend, "_discover", lambda: ("nanocopm.sh", False))
    monkeypatch.setattr(nanocop_backend, "_run_nanocop",
                        lambda *a: ("x is a modal (s4/vary) Theorem\n", 0))


def test_a_nanocop_verdict_names_its_logic_and_the_frame_is_an_option_of_prove(script):
    reflexive = Implies(Box(p), p)                                # valid in S4, not in K
    verdict = api.prove(reflexive, backends=["nanocop"], frame="S4")
    assert (verdict.status, verdict.logic) == ("proved", "modal")
    assert run_backend("nanocop", Atom("=", [A, A])).logic == "modal"
    assert "edit LOGIC" in api.prove(reflexive, backends=["nanocop"], frame="D").detail
    assert "'K'" in api.prove(reflexive, backends=["nanocop"], frame="K").detail
    with pytest.raises(ValueError, match="unknown frame"):
        api.prove(reflexive, backends=["nanocop"], frame="S17")


def test_answers_for_two_frames_are_not_compared(script):
    reflexive = Implies(Box(p), p)
    ask = dict(backends=["nanocop", "modal-tableau"], logic="modal", jobs=1, require_agreement=2)
    # With the frame named both answer for S4 and agree.
    assert portfolio_prove(reflexive, frame="S4", **ask).agreement == ("nanocop", "modal-tableau")
    # Without it nanoCoP-M would answer for S4 (valid) and the tableau for K (invalid): no contradiction.
    verdict = portfolio_prove(reflexive, **ask)
    assert verdict.status == "unknown" and "pass frame=" in verdict.detail


def test_the_cross_check_asks_about_the_domains_the_script_ran_with(script):
    # The Barcan formula ∀x □P(x) → □∀x P(x) holds with constant domains and fails with varying ones: a
    # successor world may have a further element without P.
    barcan = Implies(Quantifier("∀", X, Box(PX)), Box(Quantifier("∀", X, PX)))
    assert "inconclusive" in run_backend("nanocop", barcan, timeout=500).detail
    # ∀x □P(x) → ∀x □P(x) holds whatever the domains are.
    assert "confirmed" in run_backend("nanocop", Implies(barcan.left, barcan.left)).detail


def test_a_name_no_command_line_can_hold_is_a_tool_that_is_not_there(nothing_installed, monkeypatch):
    # subprocess refuses a NUL character with a ValueError before it starts anything.
    monkeypatch.setattr(protocol, "_VERSION_CACHE", {})
    assert protocol._wsl_which("e\0prover") is None
    assert protocol._binary_version("e\0prover", use_wsl=False) is None


# --- a path on its way through WSL's shell -----------------------------------------------------------

#: Folder names Windows allows and a shell reads something into.
SHELL_NAMES = ["O'Neil", "R&D", "$HOME", "a b", "x;y (1)", "`id`", "Ägnes"]


def test_an_ordinary_path_is_written_as_it_is():
    assert wsl_command("vampire", "--mode", "casc", "/mnt/c/Temp/x_1.p") == [
        "wsl.exe", "vampire", "--mode", "casc", "/mnt/c/Temp/x_1.p"]


@pytest.mark.parametrize("name", SHELL_NAMES)
def test_an_argument_a_shell_would_read_is_never_part_of_its_command(name):
    path = f"/mnt/c/{name}/x.p"
    line = wsl_command("/opt/my tools/vampire", "--mode", "casc", path)
    assert line[:4] == ["wsl.exe", "-e", "bash", "-lc"]
    assert line[4] == "'/opt/my tools/vampire' \"$@\""
    assert line[6:] == ["--mode", "casc", path]
    assert wsl_command("~/bin/vampire", path)[4] == '~/bin/vampire "$@"'      # the shell finds the home folder


@pytest.mark.parametrize("name", SHELL_NAMES)
def test_the_shell_line_twee_needs_holds_the_path_as_one_word(monkeypatch, name):
    path = f"/mnt/c/{name}/x.p"
    fake = _Recorder(b"RESULT: GaveUp\n")
    monkeypatch.setattr(subprocess, "run", fake)
    monkeypatch.setattr(twee_entailment, "_to_wsl_path", lambda windows_path: path)
    twee_entailment._spawn_twee("cnf(a, axiom, a = b).", timeout=5, use_wsl=True, twee_cmd="~/.local/bin/twee")
    [(command, _options)] = fake.calls
    assert command[:4] == ["wsl.exe", "-e", "bash", "-lc"]
    assert shlex.split(command[4]) == ["~/.local/bin/twee", "--quiet", path]


@pytest.mark.skipif(not protocol._wsl_has_binary("wslpath"), reason="needs WSL")
@pytest.mark.parametrize("name", SHELL_NAMES)
def test_wsl_hands_every_path_on_unchanged(name):
    assert to_wsl_path(f"C:\\{name}\\x.p") == f"/mnt/c/{name}/x.p"
    assert run_tool(wsl_command("printf", "%s", f"/mnt/c/{name}"), timeout=30).stdout == f"/mnt/c/{name}"
