"""What ``check``, ``repair`` and ``diagnose`` say about a formula and a signature.

A signature finds four kinds of mistakes: an unknown symbol, a wrong number of arguments and a
wrong sort, and each is reported as what it is. The kind comes from what the signature declares,
never from a word in the message, which quotes the caller's own names.
"""
import json

import pytest

from unicode_logic_kit import Signature, api
from unicode_logic_kit.__main__ import main
from unicode_logic_kit.mcp import server

SORTED = Signature.from_dict({
    "sorts": ["Human", "City"],
    "predicates": {"Mortal": {"arity": 1, "arg_sorts": ["Human"]}},
    "functions": {}, "constants": {"paris": "City", "alice": "Human"}, "subsorts": {}})
PLAIN = Signature.from_dict({
    "sorts": [], "predicates": {"P": {"arity": 1, "arg_sorts": None}}, "functions": {},
    "constants": {"alice": None}, "subsorts": {}})

#: Paris is a city, and Mortal speaks about humans.
MISMATCH = "Mortal(paris:City)"


def test_a_sort_mismatch_is_one_error_of_that_kind():
    (error,) = api.check(MISMATCH, signature=SORTED, dialect="msfol").signature_errors
    assert error["kind"] == "sort_mismatch"
    assert "City" in error["message"] and "Human" in error["message"]
    assert api.check("Mortal(alice:Human)", signature=SORTED, dialect="msfol").ok is True


def test_the_next_repair_step_names_the_sort_mismatch():
    step = next(api.repair(MISMATCH, signature=SORTED, dialect="msfol"))
    assert step.converged is False
    assert "sort mismatch" in step.suggestion and "City" in step.suggestion


def test_the_server_diagnoses_a_sort_mismatch():
    answer = server.diagnose(MISMATCH, signature=SORTED.to_dict(), dialect="msfol")
    assert answer["ok"] is False and "sort mismatch" in answer["suggestion"]


@pytest.mark.parametrize("text, kind, symbol", [
    ("Hotel(alice)", "unknown_predicate", "Hotel"),
    ("Resort(alice)", "unknown_predicate", "Resort"),
    ("Sorted(alice)", "unknown_predicate", "Sorted"),
    ("P(consort)", "unknown_constant", "consort"),
    ("P(resort(alice))", "unknown_function", "resort"),
])
def test_the_name_of_a_symbol_does_not_change_the_kind_of_its_error(text, kind, symbol):
    # The signature has no sorts, so nothing can have a wrong one.
    (error,) = api.check(text, signature=PLAIN).signature_errors
    assert (error["kind"], error["symbol"]) == (kind, symbol)


def test_a_wrong_arity_is_named_with_both_numbers():
    step = next(api.repair("P(alice, alice)", signature=PLAIN))
    assert "wrong arity" in step.suggestion
    assert "2 argument(s)" in step.suggestion and "declares 1" in step.suggestion


@pytest.mark.parametrize("content", ['["P"]', '3', '"P"', 'null', '{"predicates": 3}', '{'])
@pytest.mark.parametrize("command", ["check", "repair"])
def test_a_signature_file_that_is_no_signature_is_an_input_error(tmp_path, capsys, command,
                                                                 content):
    path = tmp_path / "signature.json"
    path.write_text(content, encoding="utf-8")
    assert main([command, "P(alice)", "--signature", str(path)]) == 3
    printed = capsys.readouterr()
    assert printed.err.strip() and "Traceback" not in printed.err


def test_a_signature_file_that_is_one_is_read(tmp_path, capsys):
    path = tmp_path / "signature.json"
    path.write_text(json.dumps(PLAIN.to_dict()), encoding="utf-8")
    assert main(["check", "P(alice)", "--signature", str(path)]) == 0
    capsys.readouterr()
