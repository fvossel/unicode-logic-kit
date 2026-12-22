r"""The LaTeX reader reads the commands it knows and refuses every other one by name.

A command whose backslash and braces are dropped leaves a legal name, and two names whose
braces are dropped leave one: both change the formula without a word.
"""

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.latex_input import LatexParsingError, latex_to_unicode, parse_latex
from unicode_logic_kit.fol.naming import NamingError, ParsingError
from unicode_logic_kit.fol.nodes import (
    At, Atom, Box, Constant, Implies, Nominal, Quantifier, Variable,
)

X = Variable("x")


@pytest.mark.parametrize("text, command", [
    (r"P(\hat{x})", r"\hat"),
    (r"\forall x\, P(\mathbf{x})", r"\mathbf"),       # the bound variable would be lost
    (r"\frac{x}{y} = z", r"\frac"),
    (r"\frac{1}{2} < x", r"\frac"),
    (r"\sqrt{x} = y", r"\sqrt"),
    (r"\foo{x} = \foox", r"\foo"),                    # two texts, both 'foox' without this
    (r"P \Rightarrow Q", r"\Rightarrow"),
    (r"\nexists x\, P(x)", r"\nexists"),
    (r"P(\alpha)", r"\alpha"),
    (r"P \- Q", r"\-"),
    (r"P \\ Q", "\\\\"),
])
def test_an_unknown_command_is_refused_by_name(text, command):
    with pytest.raises(LatexParsingError) as caught:
        parse_latex(text)
    assert f"the LaTeX command {command} is not one this reader knows" in str(caught.value)


def test_an_unknown_command_is_not_the_lambek_under():
    r"""In the Lambek mode a backslash is the connective "under": \backslash writes it, and
    the backslash of a command the reader does not know must not become one."""
    assert "\\" in latex_to_unicode(r"A \backslash B")
    with pytest.raises(LatexParsingError, match="not one this reader knows"):
        parse_latex(r"A \- B", lambek=True)


@pytest.mark.parametrize("command", [
    "text", "mathrm", "mathit", "textrm", "textit", "texttt", "mathtt", "operatorname",
])
def test_a_font_that_leaves_the_word_what_it_is_is_unwrapped(command):
    assert parse_latex(rf"\{command}{{Human}}(\{command}{{alice}})") == Atom(
        "Human", [Constant("alice")])
    # It keeps its distance from the command in front of it.
    assert parse_latex(rf"\forall\{command}{{x}}\, P(x)") == Quantifier(
        "∀", X, Atom("P", [X]))


@pytest.mark.parametrize("text", [
    r"P(\mathit{a}\mathit{b})", r"P({a}{b})", r"P(a{b})", r"P(\text{a}b)", r"P({ab}{cd})",
])
def test_two_names_in_braces_do_not_become_one(text):
    with pytest.raises((ParsingError, NamingError)):
        parse_latex(text)


@pytest.mark.parametrize("text", [
    r"\left( P(x) \rightarrow Q(x) \right)",
    r"\bigl( P(x) \to Q(x) \bigr)",
    r"\Bigg({P(x)} \: \implies \; {Q(x)}\Bigg)",
    r"{P}({x}) \to {Q}({x})",
])
def test_size_spacing_and_grouping_say_nothing(text):
    assert parse_latex(text) == Implies(Atom("P", [X]), Atom("Q", [X]))


@pytest.mark.parametrize("name", ["i", "w1", "world", "world_1", "a_b_c", "é", "ß2", "日", "1a"])
def test_a_nominal_reads_back_whatever_it_is_called(name):
    """The writer sets the name of ``@`` as a subscript; the grammar has ``@`` and the name
    side by side, for every name a nominal may have."""
    p = Atom("P", [])
    for node in (At(Nominal(name), p), At(Nominal(name), Box(At(Nominal("j"), p)))):
        assert MSFLParser(modal=True).parse(node.to_unicode_str()) == node
        assert parse_latex(node.to_latex(), modal=True) == node


@pytest.mark.parametrize("text", [r"@_i P", r"@_{i} P", r"@_{\mathsf{i}} P", "@i P"])
def test_the_subscript_of_at_may_have_braces_or_none(text):
    assert parse_latex(text, modal=True) == At(Nominal("i"), Atom("P", []))
