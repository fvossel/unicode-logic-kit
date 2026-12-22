"""One item of a batch neither ends the batch nor changes what is written about the others.

* What the content of a task causes is that task's result; only a wrong call raises.
* The cache key is made of what really decides: the chain of the detected logic, the version of
  the kit, a stable text of every option. A task that has no key is decided without the cache.
* A results file that an interrupted run cut is continued on a line of its own.
* A statement about a world is made only of a world the model has.
"""

import json

import pytest

from unicode_logic_kit import MSFLParser, api
from unicode_logic_kit.eval import batch
from unicode_logic_kit.eval._jsonl import append_rows, finish_last_line
from unicode_logic_kit.eval.batch import _cache_key, batch_decide
from unicode_logic_kit.eval.explain import explain_countermodel
from unicode_logic_kit.fol.nodes import Atom, Not
from unicode_logic_kit.fol.signature import Signature
from unicode_logic_kit.semantics.kripke import KripkeModel

GOOD = {"id": "good", "formula": "P(a) → P(a)"}
modal = MSFLParser(modal=True).parse
parse = MSFLParser().parse


def nested(depth):
    formula = Atom("P", ())
    for _ in range(depth):
        formula = Not(formula)
    return formula


# ---------------------------------------------------------------------------
# One item is one result
# ---------------------------------------------------------------------------

OUTSIDE = ["P ⊗ Q", "¬(P ⊗ Q)", "λx. P(x)", "(λx. P(x))(a)", "Pos(P)", "∃Q ∀x Q(x)", "=(x)",
           "∀x ∃y/{x} (x = y)"]


@pytest.mark.parametrize("jobs", [1, 2])
def test_a_formula_outside_the_fragment_is_its_own_result(jobs):
    tasks = [{"id": text, "formula": text} for text in OUTSIDE]
    results = batch_decide([*tasks[:4], GOOD, *tasks[4:]], jobs=jobs)
    assert [r["id"] for r in results] == [*OUTSIDE[:4], "good", *OUTSIDE[4:]]
    for result in results:
        expected = "proved" if result["id"] == "good" else "unknown"
        assert result["verdict"]["status"] == expected
        assert expected == "proved" or result["verdict"]["detail"]


def test_a_formula_of_a_logic_the_named_backends_do_not_decide_is_its_own_result():
    results = batch_decide([{"id": "modal", "formula": "□P → □P"}, GOOD], backends=["z3"])
    assert [r["verdict"]["status"] for r in results] == ["unknown", "proved"]
    assert results[0]["verdict"]["reason"] == "unsupported"
    assert "does not support logic 'modal'" in results[0]["verdict"]["detail"]


def test_an_exception_of_a_route_is_an_error_of_the_task_and_is_not_cached(tmp_path, monkeypatch):
    real = api.prove

    def fragile(formula, *args, **options):
        if formula == parse("Q"):
            raise OSError("no more handles")
        return real(formula, *args, **options)

    monkeypatch.setattr(api, "prove", fragile)
    results = batch_decide([{"id": "q", "formula": "Q"}, GOOD], cache_dir=str(tmp_path))
    assert [r["verdict"]["status"] for r in results] == ["error", "proved"]
    assert "no more handles" in results[0]["verdict"]["detail"]
    assert len(list(tmp_path.glob("*.json"))) == 1


@pytest.mark.parametrize("call, error, message", [
    ({"backends": ["nosuch"]}, ValueError, "unknown backend 'nosuch'"),
    ({"backends": ["z3"], "logic": "modal"}, ValueError, "does not support logic 'modal'"),
    ({"logic": "nosuch"}, ValueError, "unknown logic 'nosuch'"),
    ({"options": {"fram": "S4"}}, ValueError, "'fram'"),
    ({"options": {"signature": {"sorts": []}}}, TypeError, "Signature"),
])
def test_a_mistake_of_the_call_still_raises(call, error, message):
    with pytest.raises(error, match=message):
        batch_decide([GOOD], **call)


# ---------------------------------------------------------------------------
# The cache
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("read, text, logic", [
    (modal, "@i P", "hybrid"), (modal, "P □→ Q", "conditional"), (modal, "□P", "modal"),
    (MSFLParser(lambek=True).parse, "A • B", "lambek"),
    (MSFLParser(linear=True).parse, "A ⊸ B", "ill"), (parse, "P", "fol")])
def test_the_key_names_the_chain_that_runs(read, text, logic, monkeypatch):
    asked = []
    real = batch.default_chain
    monkeypatch.setattr(batch, "default_chain", lambda name: asked.append(name) or real(name))
    _cache_key(read(text), [], None, "auto", 1000, {})
    # one premise of that logic is enough, as for prove
    _cache_key(parse("Q"), [read(text)], None, "auto", 1000, {})
    assert asked == [logic, logic]


def test_an_answer_of_another_version_of_the_kit_is_not_served(monkeypatch):
    before = _cache_key(modal("P □→ Q"), [], None, "auto", 1000, {})
    assert before == _cache_key(modal("P □→ Q"), [], None, "auto", 1000, {})
    monkeypatch.setattr("unicode_logic_kit.__version__", "0.0.1")
    assert _cache_key(modal("P □→ Q"), [], None, "auto", 1000, {}) != before


def test_a_signature_is_an_option_with_and_without_the_cache(tmp_path):
    signature = Signature.from_dict({"functions": {"f": {"arity": 1, "arg_sorts": ["A"],
                                                         "result_sort": "B"}}, "sorts": ["A", "B"]})
    task = {"id": "f", "formula": MSFLParser(many_sorted=True).parse("∃x:B x = f(carl:A)")}
    # a function into B has a value in B
    for call in ({}, {"cache_dir": str(tmp_path)}, {"cache_dir": str(tmp_path)}):
        [result] = batch_decide([task], options={"signature": signature}, **call)
        assert result["verdict"]["status"] == "proved"
    assert result["cached"] is True
    # another signature is another question
    [other] = batch_decide([task], options={"signature": Signature.from_dict({})},
                           cache_dir=str(tmp_path))
    assert other["cached"] is False


@pytest.mark.parametrize("one, other", [
    ({"k": (1, 2)}, {"k": (2, 1)}), ({"k": {1, 2}}, {"k": {1, 3}}), ({"k": {1}}, {"k": [1]}),
    ({"k": {"a": 1}}, {"k": {"a": 2}}), ({"k": parse("P")}, {"k": parse("Q")}),
    ({"k": 1}, {"k": "1"}), ({"k": {1: "a"}}, {"k": {"1": "a"}})])
def test_different_options_have_different_keys_and_equal_ones_the_same(one, other):
    def key(options):
        return _cache_key(parse("P"), [], ["z3"], "fol", 1000, options)

    assert key(one) == key(dict(one)) is not None
    assert key(one) != key(other)


def test_what_has_no_stable_text_is_decided_without_the_cache(tmp_path):
    assert _cache_key(parse("P"), [], None, "fol", 1000, {"k": lambda: 1}) is None
    deep = {"id": "deep", "formula": nested(1500)}          # an even number of ¬: P, no theorem
    for jobs in (1, 2):
        results = batch_decide([deep, GOOD], cache_dir=str(tmp_path), jobs=jobs)
        assert [r["verdict"]["status"] for r in results] == ["refuted", "proved"]
        assert results[0]["cached"] is False


# ---------------------------------------------------------------------------
# A results file that ends in the middle of a row
# ---------------------------------------------------------------------------

ROWS = [{"id": 1, "text": "x ≤ y"}, {"id": 2, "text": "z"}]
WHOLE = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in ROWS).encode("utf-8")


@pytest.mark.parametrize("cut", range(len(WHOLE) + 1))
def test_a_file_cut_at_any_byte_is_continued_readably(tmp_path, cut):
    path = tmp_path / "rows.jsonl"
    path.write_bytes(WHOLE[:cut])
    append_rows(str(path), [{"id": 3}])
    read = [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]
    first = len((json.dumps(ROWS[0], ensure_ascii=False)).encode("utf-8"))
    # a row survives when its last byte is there, with or without its line break
    kept = ROWS[:(cut >= first) + (cut >= len(WHOLE) - 1)]
    assert read == [*kept, {"id": 3}]


def test_a_last_line_longer_than_one_block_is_cut_whole(tmp_path):
    path = tmp_path / "rows.jsonl"
    path.write_bytes(b'{"id": 1}\n{"text": "' + b"x" * 200_000)
    finish_last_line(str(path))
    assert path.read_bytes() == b'{"id": 1}\n'
    finish_last_line(str(tmp_path / "missing.jsonl"))
    assert not (tmp_path / "missing.jsonl").exists()


def test_a_text_that_utf_8_cannot_write_is_escaped(tmp_path):
    path = tmp_path / "rows.jsonl"
    append_rows(str(path), [{"text": "\ud800"}, {"text": "≤"}])
    assert [json.loads(line)["text"] for line in path.read_bytes().splitlines()] == ["\ud800", "≤"]


def test_the_batch_results_file_is_continued_too(tmp_path):
    path = tmp_path / "results.jsonl"
    path.write_bytes(b'{"id": "old"}\n{"id": "cu')
    batch_decide([GOOD], results_path=str(path))
    assert [json.loads(line)["id"] for line in path.read_text("utf-8").splitlines()] == [
        "old", "good"]


# ---------------------------------------------------------------------------
# Definitions against molecules
# ---------------------------------------------------------------------------

def _chem_batch():
    pytest.importorskip("rdkit", reason="chem_batch builds structures with RDKit")
    from unicode_logic_kit.eval.chem_batch import check_definitions
    return check_definitions


HAS_CARBON = {"id": "hasC", "formula": "?[X]: c(X)"}


def test_an_interrupted_run_has_a_readable_row_for_every_pair_after_the_resume(tmp_path):
    check = _chem_batch()
    path = tmp_path / "rows.jsonl"
    check([HAS_CARBON], ["CCO", "C"], results_path=str(path))
    whole = path.read_bytes()
    path.write_bytes(whole[:whole.index(b"\n") + 40])            # the second row, cut in the middle
    resumed = check([HAS_CARBON], ["CCO", "C"], results_path=str(path))
    assert (len(resumed.rows), resumed.skipped) == (1, 1)
    rows = [json.loads(line) for line in path.read_text("utf-8").splitlines()]
    assert [(r["smiles"], r["holds"]) for r in rows] == [("CCO", True), ("C", True)]


def test_a_definition_that_does_not_parse_is_recorded_once(tmp_path):
    check = _chem_batch()
    path = tmp_path / "rows.jsonl"
    definitions = [{"id": "bad", "formula": "?[X: c("}, HAS_CARBON]
    runs = [check(definitions, ["C"], results_path=str(path)) for _ in range(3)]
    assert [(len(run.rows), run.skipped) for run in runs] == [(2, 0), (0, 2), (0, 2)]
    rows = [json.loads(line) for line in path.read_text("utf-8").splitlines()]
    assert [(r["def_id"], r["status"]) for r in rows] == [("bad", "parse_error"), ("hasC", "ok")]


@pytest.mark.parametrize("formula, dialect, unknown", [
    ("?[X]: (c(X) & ~$false)", "tptp", None), ("|{x : C(x)}| ≥ 2", "unicode", None),
    ("∃x ∃y x ≠ y", "unicode", None),
    # the reader spells a predicate with a capital, so the class name is reported as Lipid
    ("?[X]: (c(X) & lipid(X))", "tptp", ["Lipid/1"])])
def test_a_built_in_symbol_is_no_unknown_predicate(formula, dialect, unknown):
    result = _chem_batch()([{"id": "d", "formula": formula}], ["CC"], dialect=dialect)
    [row] = result.rows
    assert row.get("unknown_predicates") == unknown
    assert (row["status"], row["holds"]) == (("ok", True) if unknown is None
                                             else ("eval_error", None))


# ---------------------------------------------------------------------------
# What is said about a countermodel
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("worlds", [("w", "v"), (1, 2)])
def test_nothing_is_said_about_a_world_the_model_does_not_have(worlds):
    everywhere = KripkeModel(worlds, valuation={w: {"P"} for w in worlds})
    text = explain_countermodel(everywhere, parse("P"))
    assert "world 0" not in text and "fails" not in text


def test_the_root_of_a_model_is_still_named_where_the_formula_fails():
    model = KripkeModel({0, 1}, valuation={1: {"P"}})
    assert explain_countermodel(model, parse("P")).endswith("At world 0 the formula fails.")
    assert "fails" not in explain_countermodel(model, parse("¬P"))
