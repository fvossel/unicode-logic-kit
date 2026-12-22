"""The rules that ``get_syntax_spec`` serves as data, held to the parsers.

The operator levels are checked by parsing every pair of operators of every dialect, the TBox row
forms by building each of them, the name shapes by parsing their examples, and the chemical
vocabulary by comparing it with the signature. What a pair of operators should parse to follows
from the served levels alone: the tighter operator takes its two neighbours, a chain of one
operator groups as its level says, and two different operators of one level do not mix.
"""
import pytest

from unicode_logic_kit import api, chem
from unicode_logic_kit.fol.nodes import Atom
from unicode_logic_kit.mcp import server
from unicode_logic_kit.mcp.syntax_spec import syntax_spec

LEVELS = syntax_spec("operators")["levels"]
HINT = {"unicode": "fol", "latex": "latex", "tptp": "tptp_bare", "prover9": "prover9"}


def _pairs():
    for dialect in HINT:
        rows = [(op, depth, row["chain"]) for depth, row in enumerate(LEVELS[dialect][1:])
                for op in row["operators"]]
        for first in rows:
            for second in rows:
                yield pytest.param(dialect, first, second, id=f"{dialect}-{first[0]}-{second[0]}")


def _expected(first, second):
    """``"left"``: (A op B) op' C; ``"right"``: A op (B op' C); ``None``: a syntax error."""
    if first[1] != second[1]:
        return "left" if first[1] < second[1] else "right"
    return first[2] if first[0] == second[0] else None


@pytest.mark.parametrize("dialect, first, second", list(_pairs()))
def test_two_operators_group_as_the_served_levels_say(dialect, first, second):
    a, b, c = ("a", "b", "c") if dialect == "tptp" else ("A", "B", "C")
    read = api.parse_any(f"{a} {first[0]} {b} {second[0]} {c}", hint=HINT[dialect])
    expected = _expected(first, second)
    if expected is None:
        assert read.ok is False
        return
    assert read.ok, read.errors
    left, right = isinstance(read.formula.left, Atom), isinstance(read.formula.right, Atom)
    assert (left, right) == ((False, True) if expected == "left" else (True, False))


@pytest.mark.parametrize("dialect", sorted(HINT))
def test_negation_is_the_tightest(dialect):
    a, b = ("a", "b") if dialect == "tptp" else ("A", "B")
    (negation,), conjunction = LEVELS[dialect][0]["operators"], LEVELS[dialect][1]["operators"][0]
    formula = api.parse_any(f"{negation} {a} {conjunction} {b}", hint=HINT[dialect]).formula
    assert type(formula).__name__ == "And" and type(formula.left).__name__ == "Not"


def test_the_table_and_the_levels_name_the_same_operators():
    for dialect in HINT:
        served = {op for row in LEVELS[dialect] for op in row["operators"]}
        assert served == {row[dialect] for row in syntax_spec("operators")["table"]} - {None}


def test_the_examples_of_the_exclusive_or_in_tptp():
    # <~> stands with <=>, looser than | and =>.
    read = lambda text: api.parse_any(text, hint="tptp_bare").formula   # noqa: E731
    assert read("a <~> b | c") == read("a <~> (b | c)")
    assert read("p => q <~> r") == read("(p => q) <~> r")


def test_every_example_of_a_predicate_name_is_one():
    rule = next(r for r in syntax_spec("naming")["rules"] if r["kind"] == "predicate")
    assert any("_" in name for name in rule["matches"])
    for name in rule["matches"]:
        assert api.parse_any(f"{name}(x)", hint="fol").formula.predicate == name
    for name in ("_Foo", "2Foo", "foo"):
        assert not api.parse_any(f"{name}(x)", hint="fol").ok


def test_the_chemistry_topic_serves_the_vocabulary_of_the_signature():
    served = syntax_spec("chemistry")["signature"]
    lists = [value for value in served.values() if isinstance(value, list)]
    names = [name for group in lists for name in group]
    assert len(names) == len(set(names))
    assert set(names) == set(chem.CHEMLOG_SIGNATURE.predicates)
    assert {"f", "cl", "br", "i", "at"} <= set(served["atom_types"])


SHAPES = syntax_spec("description-logic")["tool_json_shapes"]


@pytest.mark.parametrize("row", SHAPES["tbox_rows"], ids=lambda row: "+".join(row["example"]))
def test_every_served_tbox_row_is_built(row):
    for key in row["example"]:
        assert f'"{key}"' in row["shape"]
    tbox, error = server._build_dl_tbox([row["example"]], "manchester")
    assert error is None and tbox is not None


def test_every_tbox_row_the_tools_read_is_served():
    assert ({frozenset(row["example"]) for row in SHAPES["tbox_rows"]}
            == {frozenset(required) for required, _ in server._DL_TBOX_SHAPES})


def test_every_abox_argument_of_the_tools_is_served():
    import inspect

    others = {"tbox", "syntax", "timeout_ms"}
    taken = set(inspect.signature(server.dl_abox_consistent).parameters) - others
    assert set(SHAPES["abox_shape"]) == taken
