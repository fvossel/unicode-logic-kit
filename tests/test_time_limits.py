"""Every public search of the kit has a time limit.

A search whose running time can explode (a bounded model search, a truth table, a tableau, a
model checker over a higher-order quantifier) takes a ``timeout`` in milliseconds and answers
within it: with its result, or with :class:`~unicode_logic_kit.SearchTimeout` when its result
has no value that means "not decided". The limit is :func:`~unicode_logic_kit._deadline.time_limited`
for every search without one of its own.

* The mechanism, on functions whose running time is known by construction.
* Real searches, each on an input measured to run far longer than its limit (each ran past
  15 s when measured on 2026-11-19; the limit here is 300 ms).
* The guard: every public function that looks like a search (a size, depth or step bound
  among its parameters, or a decision word in its name), or that calls a search with a time
  limit, takes a time limit, or is listed in :data:`NOT_SEARCHES` or
  :data:`CALLS_A_SEARCH` with the reason it takes none.
"""

import dis
import importlib
import inspect
import math
import pkgutil
import re
import time
import types

import pytest

import unicode_logic_kit
from unicode_logic_kit import SearchTimeout
from unicode_logic_kit._deadline import (
    TIME_LIMITED, check_deadline, current_deadline, time_limited,
)

#: A limit far below what the slow inputs need, and the time a call may take to end after it.
LIMIT_MS = 300
SLACK_S = 5.0


# ---------------------------------------------------------------------------
# The mechanism
# ---------------------------------------------------------------------------

@time_limited
def _count(n, *, step=1):
    """Count to ``n``.

    Args:
        n: how far.
    """
    total = 0
    for _ in range(n):
        total += step
    return total


@time_limited
def _raises():
    raise KeyError("own")


@time_limited
def _inner():
    while True:
        pass


@time_limited
def _outer(inner_timeout=None):
    if inner_timeout is None:
        return _inner()
    return _inner(timeout=inner_timeout)


@time_limited(cooperative=True)
def _cooperative():
    seen = current_deadline()
    while True:
        check_deadline("_cooperative")
        time.sleep(0.01)
        assert current_deadline() == seen


def _ends_in_time(call):
    start = time.perf_counter()
    with pytest.raises(SearchTimeout):
        call()
    elapsed = time.perf_counter() - start
    assert elapsed < SLACK_S, f"took {elapsed:.1f} s to end"
    return elapsed


def test_without_a_limit_the_call_is_unchanged():
    assert _count(10) == 10
    assert _count(10, step=2) == 20
    assert _count(10, timeout=5000) == 10


def test_a_search_past_its_limit_raises_and_ends_soon():
    elapsed = _ends_in_time(lambda: _count(10 ** 12, timeout=LIMIT_MS))
    assert elapsed >= LIMIT_MS / 1000.0 * 0.9


@pytest.mark.parametrize("bad", [0, -5, True, math.nan, "100"])
def test_a_limit_must_be_a_positive_number_of_milliseconds(bad):
    with pytest.raises(ValueError, match="timeout must be a positive number"):
        _count(1, timeout=bad)


def test_the_signature_and_the_docstring_show_the_limit():
    parameters = inspect.signature(_count).parameters
    assert list(parameters) == ["n", "step", "timeout"]
    assert parameters["timeout"].kind is inspect.Parameter.KEYWORD_ONLY
    assert parameters["timeout"].default is None
    assert "**Time limit.**" in _count.__doc__
    # The note sits at the indentation of the body, so it ends the Args section. Python 3.13 takes
    # that indentation out of a docstring when it compiles it; cleandoc does so on every version.
    assert "\nArgs:\n    n: how far.\n\n**Time limit.**" in inspect.cleandoc(_count.__doc__)
    assert _count in TIME_LIMITED


def test_an_exception_of_the_search_itself_propagates():
    with pytest.raises(KeyError, match="own"):
        _raises(timeout=5000)
    with pytest.raises(KeyError, match="own"):
        _raises()


def test_a_call_inside_inherits_the_enclosing_limit():
    _ends_in_time(lambda: _outer(timeout=LIMIT_MS))


def test_an_inner_limit_cannot_outlast_the_enclosing_one():
    _ends_in_time(lambda: _outer(60000, timeout=LIMIT_MS))


def test_a_cooperative_search_reads_and_checks_its_deadline():
    assert current_deadline() is None
    _ends_in_time(lambda: _cooperative(timeout=LIMIT_MS))
    assert current_deadline() is None          # reset after the call


def test_a_function_with_its_own_timeout_is_refused():
    def own(x, timeout=None):
        return x

    with pytest.raises(TypeError, match="already takes a timeout"):
        time_limited(own)


# ---------------------------------------------------------------------------
# Real searches, each on an input measured to run far past its limit
# ---------------------------------------------------------------------------

def _tautology(n):
    """(P0 ∨ ¬P0) ∧ … ∧ (Pn-1 ∨ ¬Pn-1): a table of 2**n rows, every one of them true."""
    from unicode_logic_kit.fol.nodes import And, Atom, Not, Or

    out = None
    for i in range(n):
        atom = Atom(f"P{i}", ())
        out = Or(atom, Not(atom)) if out is None else And(out, Or(atom, Not(atom)))
    return out


def _excluded_middle(predicates):
    """∀x (Q(x) ∨ ¬Q(x)) for every Q: valid, so the model search sees every structure."""
    from unicode_logic_kit.fol.nodes import And, Atom, Not, Or, Quantifier, Variable

    x = Variable("x")
    parts = [Quantifier("∀", x, Or(Atom(q, (x,)), Not(Atom(q, (x,))))) for q in predicates]
    out = parts[0]
    for part in parts[1:]:
        out = And(out, part)
    return out


def _hard_alc_concept(holes=7):
    """One more pigeon than ``holes``, every pigeon in some hole and no two in one:
    unsatisfiable, and a search that splits disjunctions has no short way to see it (every
    refutation by case splits is exponential in the number of holes). It needs 17 000 steps
    for 4 holes. A contradiction between restrictions of one element would not do: the
    tableau looks at those before it splits anything."""
    from unicode_logic_kit.dl.concepts import And, Atomic, Not, Or

    c = None
    for i in range(holes + 1):
        somewhere = Atomic(f"P{i}H0")
        for k in range(1, holes):
            somewhere = Or(somewhere, Atomic(f"P{i}H{k}"))
        c = somewhere if c is None else And(c, somewhere)
    for k in range(holes):
        for i in range(holes + 1):
            for j in range(i + 1, holes + 1):
                c = And(c, Or(Not(Atomic(f"P{i}H{k}")), Not(Atomic(f"P{j}H{k}"))))
    return c


def _truth_table_case():
    from unicode_logic_kit.semantics.truthtable import is_tautology

    return lambda: is_tautology(_tautology(22), timeout=LIMIT_MS)


def _model_finder_case():
    from unicode_logic_kit.semantics.modelfinder import is_valid_finite

    formula = _excluded_middle(["P"] + [f"Q{i}" for i in range(6)])
    return lambda: is_valid_finite(formula, max_size=6, max_candidates=10 ** 12,
                                   timeout=LIMIT_MS)


def _tableau_case():
    from unicode_logic_kit import dl

    return lambda: dl.concept_satisfiable(_hard_alc_concept(), timeout=LIMIT_MS)


def _sphere_case():
    from unicode_logic_kit import MSFLParser
    from unicode_logic_kit.semantics.conditional import cf_valid

    valid = MSFLParser(modal=True).parse("((P □→ Q) ∧ (P □→ R)) → (P □→ (Q ∧ R))")
    return lambda: cf_valid(valid, 3, timeout=LIMIT_MS)


def _asp_case():
    pytest.importorskip("clingo")
    from unicode_logic_kit.fol.nodes import Atom, Not, Or, Quantifier, Variable
    from unicode_logic_kit.semantics.asp_models import asp_minimal_models

    x = Variable("x")
    premises = [Quantifier("∀", x, Or(Atom(f"R{i}", (x,)), Not(Atom(f"R{i}", (x,)))))
                for i in range(8)]
    # 2**24 models at size 3, each one handed back to Python: the search is cut while clingo
    # is between two of them, or while it searches for the next one
    return lambda: asp_minimal_models(premises, set(), size=3, timeout=LIMIT_MS)


def _contradiction_case():
    from unicode_logic_kit.fol.nodes import Not
    from unicode_logic_kit.semantics.truthtable import is_contradiction

    return lambda: is_contradiction(Not(_tautology(22)), timeout=LIMIT_MS)


def _whole_table_case():
    from unicode_logic_kit.semantics.truthtable import truth_table

    return lambda: truth_table(_tautology(22), timeout=LIMIT_MS)


@pytest.mark.parametrize("case", [_truth_table_case, _contradiction_case, _whole_table_case,
                                  _model_finder_case, _tableau_case, _sphere_case, _asp_case],
                         ids=["truth-table", "contradiction", "whole-table", "model-finder",
                              "alc-tableau", "spheres", "clingo"])
def test_a_real_search_ends_at_its_limit(case):
    _ends_in_time(case())


def test_the_same_searches_answer_small_questions_within_a_limit():
    """The limit changes nothing for a search that finishes: hand-checked answers."""
    from unicode_logic_kit import MSFLParser, dl
    from unicode_logic_kit.dl.concepts import And, Atomic, Not
    from unicode_logic_kit.semantics.conditional import cf_valid
    from unicode_logic_kit.semantics.modelfinder import is_valid_finite
    from unicode_logic_kit.semantics.truthtable import is_tautology

    mp = MSFLParser(modal=True).parse
    assert is_tautology(_tautology(3), timeout=10000) is True
    assert is_valid_finite(_excluded_middle(["P"]), max_size=2, timeout=10000) is True
    assert dl.concept_satisfiable(And(Atomic("A"), Not(Atomic("A"))), timeout=10000) is False
    # antecedent strengthening fails in every Lewis class, already on two worlds
    assert cf_valid(mp("(P □→ Q) → ((P ∧ R) □→ Q)"), 2, timeout=10000) is False
    assert cf_valid(mp("P □→ P"), 2, timeout=10000) is True


# ---------------------------------------------------------------------------
# The guard
# ---------------------------------------------------------------------------

SEARCH_PARAMETER = re.compile(r"^(max_\w+|bound|depth|steps|limit)$")
SEARCH_NAME = re.compile(
    r"(valid|countermodel|satisfiab|decide|derivab|prove|search|entail|refute|model|consisten"
    r"|subsum|equivalen|tautolog|classif|instance|realiz|minimal|bounds|query|holds)")
TIME_PARAMETER = re.compile(r"(timeout|time_limit|deadline|budget)")

#: Public functions the guard's pattern takes for a search that are none, and why.
NOT_SEARCHES = {
    "api.repair": "max_attempts calls of the caller's own fixer; no search of the kit",
    "atp.eprover_backend.eprover_available": "looks for a binary",
    "atp.finite_domain.verify_model": "evaluates sentences in one given finite structure",
    "atp.kripke_enum.kripke_model_from_dict": "converts a model",
    "atp.kripke_enum.kripke_model_to_dict": "converts a model",
    "atp.prover9_entailment.generate_prover9_input_with_mapping": "writes a problem text",
    "atp.z3_fuzzy_kripke.fuzzy_kripke_model_from_dict": "converts a model",
    "atp.z3_fuzzy_kripke.fuzzy_kripke_model_to_dict": "converts a model",
    "atp.z3_fuzzy_kripke.fuzzy_modal_countermodel":
        "its options go to fuzzy_modal_search, whose timeout (10 s by default) bounds it",
    "atp.z3_models.model_assignment": "reads a solver's model",
    "dl.tableau.is_tautological_role_inclusion": "compares two role expressions",
    "dl.translate.subsumption_to_fol": "writes a formula",
    "eval.converses.validate_converses": "checks declarations against each other",
    "eval.datasets.logicbench.solve_example":
        "a dataset driver: the caller bounds its prover calls through prove_kwargs",
    "eval.datasets.proverqa.convert_proverqa_formulas": "reads a dataset",
    "eval.datasets.proverqa.load_proverqa": "reads a dataset",
    "eval.datasets.proverqa.parse_proverqa_formula": "reads a formula",
    "eval.explain.explain_countermodel": "writes English text about a given model",
    "eval.explain.explain_proof": "writes English text about a given proof",
    "eval.predicate_match.align_symbols": "matches symbol names (polynomial)",
    "eval.predicate_match.aligned_exact_match": "matches symbol names (polynomial)",
    "eval.predicate_match.formulas_are_matched_identical": "matches symbol names (polynomial)",
    "eval.predicate_match.match_predicates": "matches symbol names (polynomial)",
    "eval.theory_check.unfold":
        "unfolds definitions to at most max_depth levels and max_nodes nodes",
    "eval.validate.validate": "checks well-formedness",
    "eval.validate.validate_text": "checks well-formedness",
    "fol.derivation.reduction_derivation": "at most limit rewriting steps",
    "fol.frames.holds_on_finite_frame": "checks one condition on one given finite frame",
    "fol.lambda_tools.reduce_trace": "at most limit rewriting steps",
    "fol.prover9_input.load_prover9": "reads a file",
    "fol.prover9_input.parse_prover9": "reads a text",
    "fol.prover9_input.parse_prover9_problem": "reads a text",
    "fol.qml.qml_validity_formula": "writes a formula",
    "hol.manyvalued.to_isabelle_k3lp_entailment":
        "writes a theory; its emit-time check visits at most MAX_MODELS valuations",
    "hol.manyvalued.to_isabelle_matrix_entailment":
        "writes a theory; its emit-time check visits at most MAX_MODELS valuations",
    "hol.manyvalued.to_thf_k3lp_entailment":
        "writes a problem; its emit-time check visits at most MAX_MODELS valuations",
    "hol.manyvalued.to_thf_matrix_entailment":
        "writes a problem; its emit-time check visits at most MAX_MODELS valuations",
    "semantics.action_models.common_knowledge_holds":
        "evaluates in one given finite model (a reachability)",
    "semantics.action_models.distributed_knowledge_holds":
        "evaluates in one given finite model",
    "semantics.free_logic.free_holds": "evaluates one formula in one given model",
    "semantics.kripke.models_at": "evaluates one formula at one world of one given model",
    "semantics.modelfinder.is_size_exhaustive": "counts the search space, searches nothing",
    "semantics.nonmonotonic.circumscription_entails_so": "writes a second-order sentence",
    "semantics.tarski.models": "evaluates one formula in one given structure",
}


#: Public functions that call a search with a time limit and take none themselves, and why. The
#: limit of an enclosing call bounds the search inside all the same. An entry goes when the
#: function takes a limit of its own.
CALLS_A_SEARCH = {
    "hol.manyvalued.to_isabelle_matrix":
        "writes a theory; its emit-time check visits at most MAX_MODELS valuations",
}


def _names_used(code):
    """The global names a function reads and the names it imports itself, nested code included."""
    for instruction in dis.get_instructions(code):
        if instruction.opname in ("LOAD_GLOBAL", "LOAD_NAME", "IMPORT_FROM"):
            yield instruction.opname, instruction.argval
    for constant in code.co_consts:
        if isinstance(constant, types.CodeType):
            yield from _names_used(constant)


def _searches_called(function):
    """The time-limited functions that ``function`` refers to in its own code."""
    limited = {search.__name__ for search in TIME_LIMITED}
    called = set()
    for how, name in _names_used(function.__code__):
        if how == "IMPORT_FROM":
            if name in limited:
                called.add(name)
        elif inspect.isfunction(function.__globals__.get(name)) \
                and function.__globals__[name] in TIME_LIMITED:
            called.add(name)
    return called


def _public_functions():
    """``(dotted name without the package, function)`` for every public function of the kit."""
    seen = set()
    for info in pkgutil.walk_packages(unicode_logic_kit.__path__, "unicode_logic_kit."):
        if any(part.startswith("_") for part in info.name.split(".")[1:]):
            continue
        try:
            module = importlib.import_module(info.name)
        except ImportError:          # a module of an optional extra that is not installed
            continue
        for name, function in sorted(vars(module).items()):
            if (name.startswith("_") or not inspect.isfunction(function)
                    or function.__module__ != info.name or function in seen):
                continue
            seen.add(function)
            yield info.name[len("unicode_logic_kit."):] + "." + name, function


def _looks_like_a_search(name, function):
    parameters = inspect.signature(function).parameters
    return (any(SEARCH_PARAMETER.match(p) for p in parameters)
            or SEARCH_NAME.search(name.rsplit(".", 1)[1]) is not None)


def _has_a_time_limit(function):
    return any(TIME_PARAMETER.search(p) for p in inspect.signature(function).parameters)


def test_every_public_search_has_a_time_limit():
    missing = [name for name, function in _public_functions()
               if _looks_like_a_search(name, function) and not _has_a_time_limit(function)
               and name not in NOT_SEARCHES]
    assert missing == [], (
        "these look like searches and take no time limit: decorate them with "
        "unicode_logic_kit._deadline.time_limited, or list them in NOT_SEARCHES with the "
        f"reason they are none: {missing}")


def test_every_public_function_that_calls_a_limited_search_has_a_time_limit():
    # A name says little: ``truth_table`` looks like no search and visits 2**n rows. What a
    # function calls says it.
    missing = {name: sorted(called) for name, function in _public_functions()
               if not _has_a_time_limit(function) and name not in NOT_SEARCHES
               and name not in CALLS_A_SEARCH and (called := _searches_called(function))}
    assert missing == {}, (
        "these call a search that takes a time limit and take none: decorate them with "
        "unicode_logic_kit._deadline.time_limited, or list them in CALLS_A_SEARCH with the "
        f"reason: {missing}")


def test_the_guard_sees_a_call_through_a_global_and_through_an_import_of_the_function():
    def by_import(formula):
        from unicode_logic_kit.semantics.truthtable import is_tautology
        return [is_tautology(part) for part in formula]

    def by_global():
        return _count(1)

    assert _searches_called(by_import) == {"is_tautology"}
    assert _searches_called(by_global) == {"_count"}
    assert _searches_called(_tautology) == set()


def test_the_list_of_non_searches_is_current():
    functions = dict(_public_functions())
    stale = [name for name in NOT_SEARCHES
             if name in functions and _has_a_time_limit(functions[name])]
    gone = [name for name in NOT_SEARCHES if name not in functions
            and not name.startswith(("eval.datasets.", "dl.owl"))]
    assert stale == [] and gone == [], (stale, gone)
