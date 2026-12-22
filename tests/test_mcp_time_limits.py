"""The MCP tools that search take ``timeout_ms`` and answer a search past it as an error.

An MCP client cannot interrupt a tool call, so every tool whose work is a search bounds it:
``timeout_ms`` (milliseconds, 10000 by default, as for ``prove``), and a search that reaches
it is the structured ``{"error": {"type": "SearchTimeout", ...}}``.
"""

import inspect

import pytest

pytest.importorskip("mcp", reason="optional [mcp] extra not installed")

from unicode_logic_kit.dl.concepts import And, Atomic, Not, Or  # noqa: E402
from unicode_logic_kit.mcp import server  # noqa: E402

SEARCH_TOOLS = ["dl_concept_satisfiable", "dl_subsumes", "dl_equivalent", "dl_abox_consistent",
                "dl_instance_check", "dl_instance_retrieval", "dl_classify", "find_countermodel",
                "probability_bounds", "probability_query", "prove", "check_equivalence",
                "check_consistency", "compare_formulas", "score_batch"]


@pytest.mark.parametrize("tool", SEARCH_TOOLS)
def test_a_searching_tool_takes_timeout_ms(tool):
    parameter = inspect.signature(getattr(server, tool)).parameters["timeout_ms"]
    assert parameter.default == 10000


def _hard_concept_text(holes=7):
    """The unsatisfiable concept of tests/test_time_limits.py: one more pigeon than holes,
    which a search that splits disjunctions refutes in exponentially many steps only."""
    clauses = []
    for i in range(holes + 1):
        somewhere = Atomic(f"P{i}H0")
        for k in range(1, holes):
            somewhere = Or(somewhere, Atomic(f"P{i}H{k}"))
        clauses.append(somewhere)
    clauses += [Or(Not(Atomic(f"P{i}H{k}")), Not(Atomic(f"P{j}H{k}")))
                for k in range(holes) for i in range(holes + 1) for j in range(i + 1, holes + 1)]
    c = clauses[0]
    for clause in clauses[1:]:
        c = And(c, clause)
    return c.to_unicode()


def test_a_search_past_its_limit_is_a_structured_error():
    answer = server.dl_concept_satisfiable(_hard_concept_text(), timeout_ms=300)
    assert answer["error"]["type"] == "SearchTimeout"


def test_a_search_within_its_limit_answers():
    answer = server.dl_concept_satisfiable("A ⊓ ¬A", timeout_ms=10000)
    assert answer["ok"] is True and answer["satisfiable"] is False
