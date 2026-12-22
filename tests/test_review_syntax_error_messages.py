"""Reporting a formula that does not parse: the report is always made, and what it says is true."""

import re

import pytest

from unicode_logic_kit.__main__ import main
from unicode_logic_kit.eval.validate import validate_text
from unicode_logic_kit.fol import _identifiers, naming
from unicode_logic_kit.fol._fol_nodes import OPERATORS, parser_ops_for_mode
from unicode_logic_kit.fol.msflparser import _REGISTRY_MODE, MSFLParser
from unicode_logic_kit.fol.naming import NamingError, ParsingError

MODAL = MSFLParser(modal=True)

# Texts whose front Earley reads as a predicate (K_a_1, a word with underscores) while the lexer of
# the message takes the agent operator K_a out of it and has no terminal for what is left.
UNLEXABLE_PREFIX = ["K_a_1 P", "Q ∧ K_a_1 P", "Say_x_2 P", "Want_b_ P", "B_a_ P"]


@pytest.mark.parametrize("text", UNLEXABLE_PREFIX)
@pytest.mark.parametrize("entry", [MODAL.parse, MODAL.parse_with_spans])
def test_every_entry_point_raises_a_documented_error(entry, text):
    with pytest.raises((NamingError, ParsingError)) as caught:
        entry(text)
    position = text.index(" P") + 2                 # the P no rule takes, counted from 1
    assert str(caught.value) == f"SYNTAX_ERROR: Unexpected character 'P' at position {position}"


def test_the_callers_of_the_parser_report_it(capsys):
    report = validate_text("K_a_1 P", parser=MODAL)
    assert report.parseable is False
    assert main(["--mode", "modal", "K_a_1 P"]) != 0
    captured = capsys.readouterr()
    assert "SYNTAX_ERROR" in captured.out + captured.err
    assert "Traceback" not in captured.out + captured.err


def test_a_prefix_that_lexes_is_still_named():
    with pytest.raises(NamingError, match="Invalid predicate 'P'"):
        MODAL.parse("K_alice P Q")


# ---------------------------------------------------------------------------
# The mixing hint knows the connectives of its mode
# ---------------------------------------------------------------------------

_PARSERS = {
    "fol": {}, "msfol": {"many_sorted": True}, "fl": {"fuzzy": True},
    "msfl": {"many_sorted": True, "fuzzy": True}, "modal": {"modal": True},
    "so": {"second_order": True}, "to_sorted": {"third_order": True, "many_sorted": True},
    "flmodal": {"fuzzy": True, "modal": True}, "dependence": {"dependence": True},
    "linear": {"linear": True},
}
# Read off the grammar page: the same-level group of the classical modes is ∧ ∨ ⊕ Ⓒ, of the fuzzy ones
# ∧ ∨ ⊗ ⊕, of the dependence mode ∧ ∨, of the linear mode ⊗ & ⊕.
_CLASSICAL, _FUZZY = "∧∨⊕Ⓒ", "∧∨⊗⊕"
_GLYPHS = {"fol": _CLASSICAL, "msfol": _CLASSICAL, "modal": _CLASSICAL, "so": _CLASSICAL,
           "to_sorted": _CLASSICAL, "fl": _FUZZY, "msfl": _FUZZY, "flmodal": _FUZZY,
           "dependence": "∧∨", "linear": "⊗&⊕"}


@pytest.mark.parametrize("mode", sorted(_PARSERS))
def test_every_mix_of_two_connectives_gets_the_hint(mode):
    parser = MSFLParser(**_PARSERS[mode])
    glyphs = _GLYPHS[mode]
    for one in glyphs:
        for other in glyphs:
            if one == other:
                continue
            with pytest.raises(NamingError) as caught:
                parser.parse(f"P {one} Q {other} R")
            message = str(caught.value)
            assert "Hint: Cannot mix" in message and "Invalid" not in message
            assert f"({one})" in message and f"({other})" in message


@pytest.mark.parametrize("mode", sorted(_REGISTRY_MODE))
def test_the_hint_lists_the_operators_the_registry_has(mode):
    ops = [op for op in parser_ops_for_mode(_REGISTRY_MODE[mode]) if op.level == "level2"]
    symbols, hint = naming.mixing_info(mode)
    assert symbols == {OPERATORS[op.node_class.__name__].unicode for op in ops}
    assert all(f"({glyph})" in hint for glyph in symbols)


def test_the_wording_of_the_hints():
    assert naming.mixing_info("dependence")[1] == (
        "Cannot mix conjunction (∧) and splitting disjunction (∨) without parentheses")
    assert naming.mixing_info("linear")[1] == (
        "Cannot mix tensor (⊗), with (&), and plus (⊕) without parentheses")
    assert naming.mixing_info("lambek")[1] == "Parenthesise nested products (•) explicitly"


# ---------------------------------------------------------------------------
# The description of a name says what the terminal takes
# ---------------------------------------------------------------------------

# A name of each terminal, and what follows its first letters in it.
_SAMPLES = {
    "PREDICATE": ("P", _identifiers.predicate_pattern),
    "SORT": (":S", _identifiers.sort_pattern),
    "NAME": ("ab", _identifiers.name_pattern),
    "CONSTANT": ("c_a", _identifiers.constant_pattern),
}


@pytest.mark.parametrize("terminal", sorted(_SAMPLES))
def test_a_description_mentions_every_kind_of_character_the_terminal_takes(terminal):
    start, pattern = _SAMPLES[terminal]
    text = _identifiers.HUMAN_READABLE_PATTERNS[terminal]
    for character, word in (("b", "letters"), ("1", "digits"), ("_", "underscores"),
                            ("\u0301", "combining marks")):
        # Something follows the character, so that one that ends a name is not misjudged.
        accepted = re.fullmatch(pattern(), start + character + "x") is not None
        assert accepted == (word in text), (terminal, word)


def test_the_message_does_not_blame_the_underscore():
    with pytest.raises(NamingError, match="underscores") as caught:
        MSFLParser().parse("Has_part x")
    assert "Invalid predicate 'Has_part'" in str(caught.value)
