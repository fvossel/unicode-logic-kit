"""A tool call is read completely or refused: nothing a client sends is dropped or guessed at.

A key of a JSON row, an argument of a call, a role slot, a dialect name and a time limit are all
input; a tool that ignores one of them answers another question than the one it was sent. The
expected values are derived next to each case.
"""
import asyncio
import json

import pytest

pytest.importorskip("mcp", reason="optional [mcp] extra not installed")

from unicode_logic_kit.mcp import chem_tools, server as s   # noqa: E402

M = "manchester"


def _refused(answer, *needles):
    assert set(answer) == {"error"}, answer
    for needle in needles:
        assert needle in answer["error"]["message"]


# ---------------------------------------------------------------------------
# Rows
# ---------------------------------------------------------------------------

class TestARowIsReadCompletely:
    def test_a_probability_row(self):
        answer = s.probability_bounds("A", [{"formula": "A", "probability": "7/10"}])
        assert (answer["lower"], answer["upper"]) == ("7/10", "7/10")

    @pytest.mark.parametrize("row, key", [
        ({"formula": "A", "prob": "7/10"}, "prob"),
        ({"formula": "A", "probability": "7/10", "lower": "9/10"}, "lower"),
        ({"formula": "A", "probability": "9/10", "condition": "B"}, "condition"),
        ({"formula": "A", "lower": "1/10", "uper": "2/10"}, "uper"),
    ])
    def test_a_constraint_with_a_key_nothing_reads(self, row, key):
        _refused(s.probability_bounds("A", [row]), "constraints[0]", repr(key))

    def test_a_fact_with_a_key_nothing_reads(self):
        row = {"atom": "P(ann)", "prob": "1/2", "given": "Q(ann)"}
        _refused(s.probability_query("P(ann)", [row]), "facts[0]", "'given'")

    def test_a_converse_with_a_key_nothing_reads(self):
        row = {"a": ["Q", 2], "b": ["R", 2], "permutation": [1, 0], "sign": "-"}
        _refused(s.compare_formulas("Q(alice, bob)", "R(bob, alice)", converses=[row]),
                 "converses[0]", "'sign'")

    def test_two_axioms_in_one_tbox_row(self):
        """∃r.∃r.A ⊑ ∃r.A holds exactly when r is transitive. Of the row that states both axioms
        only one was read, and the subsumption was answered with no."""
        question = ("∃r.∃r.A", "∃r.A")
        rows = [{"subrole": "s", "suprole": "r"}, {"transitive": "r"}]
        assert s.dl_subsumes(*question, tbox=rows)["subsumes"] is True
        assert s.dl_subsumes(*question, tbox=rows[:1])["subsumes"] is False
        _refused(s.dl_subsumes(*question, tbox=[{**rows[0], **rows[1]}]), "tbox[0]")

    @pytest.mark.parametrize("row, key", [
        ({"sub": "A", "sup": "B", "transitive": "r"}, "transitive"),
        ({"equiv": ["A", "B"], "sub": "A"}, "sub"),
        ({"functionaldata": "d", "note": "at most one"}, "note"),
        ({"chain": ["r", "s"], "suprole": "t", "subrole": "r"}, "subrole"),
    ])
    def test_a_tbox_row_with_a_key_nothing_reads(self, row, key):
        _refused(s.dl_concept_satisfiable("A", tbox=[row]), "tbox[0]", repr(key))


def test_an_argument_the_tool_does_not_have_is_refused_over_the_wire():
    """P does not follow from nothing; it follows from P. ``premise`` is no argument of
    ``prove``, and dropping it would answer the first question."""
    server = s.create_server()

    def call(**arguments):
        result = asyncio.run(server.call_tool("prove", arguments))
        return result.structured_content or json.loads(result.content[0].text)

    assert call(conclusion="P", premises=["P"])["status"] == "proved"
    _refused(call(conclusion="P", premise=["P"]), "prove", "'premise'", "'premises'")


# ---------------------------------------------------------------------------
# Role, data-property and datatype slots
# ---------------------------------------------------------------------------

class TestARoleSlotIsReadAsARole:
    #: b has only B-successors along r, and a is no B.
    CONCEPTS = [["b", "r only B"], ["a", "not B"]]

    def test_the_named_role(self):
        # r(b, a) makes a a B.
        assert s.dl_abox_consistent(self.CONCEPTS, [["b", "a", "r"]], syntax=M)["consistent"] is False

    @pytest.mark.parametrize("call", [
        # (inverse r)(a, b) is r(b, a), which is inconsistent as above; read as a role NAMED
        # "inverse r" it was consistent.
        lambda c: s.dl_abox_consistent(c, [["a", "b", "inverse r"]], syntax=M),
        lambda c: s.dl_abox_consistent([["b", "∀r.B"], ["a", "¬B"]], [["a", "b", "r⁻"]]),
        lambda c: s.dl_abox_consistent(c, [["a", "b", "s"]], syntax=M,
                                       tbox=[{"subrole": "s", "suprole": "inverse r"}]),
        lambda c: s.dl_abox_consistent(c, [], syntax=M, negative_roles=[["a", "b", "inverse r"]]),
        lambda c: s.dl_abox_consistent(c, [], syntax=M, tbox=[{"transitive": "inverse r"}]),
        lambda c: s.dl_abox_consistent(c, [], syntax=M,
                                       tbox=[{"chain": ["r", "inverse s"], "suprole": "r"}]),
        lambda c: s.dl_abox_consistent(c, [], syntax=M,
                                       tbox=[{"disjointroles": ["r", "inverse s"]}]),
        lambda c: s.dl_abox_consistent(c, [], syntax=M,
                                       tbox=[{"domainrole": "inverse r", "domain": "B"}]),
    ], ids=["role", "glyph", "suprole", "negative", "transitive", "chain", "disjoint", "domain"])
    def test_an_inverse_role_is_refused_like_in_a_concept(self, call):
        answer = call(self.CONCEPTS)
        assert answer["error"]["type"] == "RoleExpressionError", answer

    def test_one_text_names_one_role_in_a_concept_and_in_a_row(self):
        # Trans(r) makes r some (r some A) an r some A.
        question = ("<http://e/r> some (<http://e/r> some A)", "<http://e/r> some A")
        answer = s.dl_subsumes(*question, tbox=[{"transitive": "<http://e/r>"}], syntax=M)
        assert answer["subsumes"] is True

    @pytest.mark.parametrize("row", [
        {"functionaldata": "d some xsd:integer"},
        {"subdata": "inverse d", "supdata": "e"},
        {"datatype": "not Digit", "definition": "xsd:integer"},
    ])
    def test_an_expression_in_a_data_slot_is_refused(self, row):
        _refused(s.dl_concept_satisfiable("A", tbox=[row], syntax=M), "tbox[0]")


# ---------------------------------------------------------------------------
# Dialect and time limit
# ---------------------------------------------------------------------------

#: ``tool -> arguments`` for every tool that takes a dialect or a time limit.
CALLS = {
    "parse_formula": {"text": "P"}, "check_formula": {"text": "P"}, "prove": {"conclusion": "P"},
    "find_countermodel": {"formula": "P"}, "check_equivalence": {"formula1": "P", "formula2": "P"},
    "diagnose": {"text": "P"}, "repair_formula": {"text": "P"},
    "translate": {"term": "P", "from_logic": "fol", "to_logic": "tptp"},
    "verbalize": {"text": "P"}, "normalize": {"text": "P", "form": "nnf"},
    "render": {"text": "P", "to": "tptp"}, "compare_formulas": {"predicted": "P", "gold": "P"},
    "score_batch": {"predictions": ["P"], "references": ["P"]},
    "check_consistency": {"formulas": ["P"]}, "get_signature": {"formulas": ["P"]},
    "truth_table": {"text": "P"}, "probability_bounds": {"conclusion": "P", "constraints": []},
    "probability_query": {"goal": "P", "facts": []},
    "dl_concept_satisfiable": {"concept": "A"}, "dl_subsumes": {"sub": "A", "sup": "B"},
    "dl_equivalent": {"c": "A", "d": "B"}, "dl_abox_consistent": {"concepts": [["alice", "A"]]},
    "dl_instance_check": {"individual": "alice", "concept": "A", "concepts": [["alice", "A"]]},
    "dl_instance_retrieval": {"concept": "A", "concepts": [["alice", "A"]]},
    "dl_classify": {"concepts": ["A"]},
    "check_molecule": {"formula": "?[X]: c(X)", "smiles": "C"},
    "check_molecules": {"formula": "?[X]: c(X)", "smiles_list": ["C"]},
    "explain_molecule_failure": {"formula": "?[X]: c(X)", "smiles": "C"},
    "simplify_definition": {"formula": "?[X]: c(X)"},
}


def _taking(parameter):
    tools = asyncio.run(s.create_server().list_tools())
    return sorted(tool.name for tool in tools if parameter in tool.input_schema["properties"])


def _tool(name):
    return getattr(chem_tools if hasattr(chem_tools, name) else s, name)


def test_the_table_has_every_tool_with_a_dialect_or_a_time_limit():
    # The dialect of get_syntax_spec filters its examples, and may be a concept syntax.
    assert set(CALLS) == (set(_taking("dialect")) | set(_taking("timeout_ms"))) - {"get_syntax_spec"}


@pytest.mark.parametrize("name", [n for n in _taking("dialect") if n != "get_syntax_spec"])
def test_an_unknown_dialect_is_answered_as_an_error(name):
    if name in ("check_molecule", "check_molecules", "explain_molecule_failure"):
        pytest.importorskip("rdkit")
    _refused(_tool(name)(**CALLS[name], dialect="klingon"), "klingon")


@pytest.mark.parametrize("limit", [0, -1])
@pytest.mark.parametrize("name", _taking("timeout_ms"))
def test_a_time_limit_that_is_none_is_answered_as_an_error(name, limit):
    _refused(_tool(name)(**CALLS[name], timeout_ms=limit), "timeout")


# ---------------------------------------------------------------------------
# Formats and fragments
# ---------------------------------------------------------------------------

class TestSimplifiedBoxNotation:
    #: "A farmer owns (something)": the owning event has the farmer for its agent.
    TEXT = "farmer.n.01\nown.v.01 Agent -1"

    @pytest.mark.parametrize("resolve", [False, True])
    def test_is_translated(self, resolve):
        answer = s.drs_to_fol(self.TEXT, format="sbn", resolve_pronouns=resolve)
        assert answer["ok"] is True
        assert answer["unicode"] == "∃e1 ∃e2 (FarmerN01(e1) ∧ OwnV01(e2) ∧ Agent(e2, e1))"
        assert answer["sbn_names"]["predicates"] == {"farmer.n.01": "FarmerN01",
                                                     "own.v.01": "OwnV01"}

    def test_a_text_that_is_none_is_a_parse_error(self):
        answer = s.drs_to_fol("[x | Farmer(x)]", format="sbn")
        assert answer.get("ok") is False or "error" in answer


@pytest.mark.parametrize("text", [
    "alice = alice",                   # true in every structure, and a column could be false
    "alice ≠ alice",
    "alice = bob ∧ alice ≠ bob",       # false in every structure, two columns could be true
    "P ∨ alice = bob",
])
def test_a_truth_table_refuses_an_equation(text):
    _refused(s.truth_table(text), "truth_table")


def test_a_truth_table_still_takes_any_other_atom():
    table = s.truth_table("P(alice) ∨ ¬P(alice)")
    assert table["is_tautology"] is True


@pytest.mark.parametrize("goal", ["P(x)", "¬P(x)"])
def test_a_goal_with_a_free_variable_has_no_probability(goal):
    # P(ann) holds with 1/2, and "P(x)" names no element: neither 0 nor 1 is its probability
    answer = s.probability_query(goal, [{"atom": "P(ann)", "prob": "1/2"}])
    assert set(answer) == {"error"}
