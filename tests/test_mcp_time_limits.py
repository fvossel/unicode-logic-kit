"""The MCP tools that search take ``timeout_ms`` and answer a search past it as an error.

An MCP client cannot interrupt a tool call, so every tool whose work is a search bounds it:
``timeout_ms`` (milliseconds, 10000 by default, as for ``prove``), and a search that reaches
it is the structured ``{"error": {"type": "SearchTimeout", ...}}``.
"""

import inspect

import pytest

pytest.importorskip("mcp", reason="optional [mcp] extra not installed")

from unicode_logic_kit.dl.concepts import And, Atomic, Exists, ForAll, Not, Or  # noqa: E402
from unicode_logic_kit.mcp import server  # noqa: E402

SEARCH_TOOLS = ["dl_concept_satisfiable", "dl_subsumes", "dl_equivalent", "dl_abox_consistent",
                "dl_instance_check", "dl_instance_retrieval", "dl_classify", "find_countermodel",
                "probability_bounds", "probability_query", "prove", "check_equivalence",
                "check_consistency", "compare_formulas", "score_batch"]


@pytest.mark.parametrize("tool", SEARCH_TOOLS)
def test_a_searching_tool_takes_timeout_ms(tool):
    parameter = inspect.signature(getattr(server, tool)).parameters["timeout_ms"]
    assert parameter.default == 10000


def _hard_concept_text(n=14):
    """The unsatisfiable concept of tests/test_time_limits.py, measured at over 15 s."""
    c = And(Exists("s", Atomic("E")), ForAll("s", Not(Atomic("E"))))
    for i in range(n):
        c = And(Or(Exists("r", Atomic(f"A{i}")), Exists("r", Atomic(f"B{i}"))), c)
        c = And(Or(Atomic(f"C{i}"), Atomic(f"D{i}")), c)
    return c.to_unicode()


def test_a_search_past_its_limit_is_a_structured_error():
    answer = server.dl_concept_satisfiable(_hard_concept_text(), timeout_ms=300)
    assert answer["error"]["type"] == "SearchTimeout"


def test_a_search_within_its_limit_answers():
    answer = server.dl_concept_satisfiable("A ⊓ ¬A", timeout_ms=10000)
    assert answer["ok"] is True and answer["satisfiable"] is False
