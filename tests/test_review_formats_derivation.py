r"""Every free text of a LaTeX derivation (a word, a category, a rule label) is escaped.

Expected commands are LaTeX's own: ``&``, ``_``, ``#``, ``%`` need a backslash in text, a
Greek letter and a comparison sign are math, so they stand between dollars.
"""

import shutil
import subprocess

import pytest

from unicode_logic_kit import CCGDerivation, MSFLParser, reduction_derivation
from unicode_logic_kit.fol.nodes import Constant


def label(rule):
    """The rule label of a one-step derivation, as it stands in the LaTeX text."""
    leaf = CCGDerivation.leaf("a", "N", Constant("john"))
    tex = CCGDerivation.unary(rule, "NP", leaf, term=Constant("john")).to_latex()
    [line] = [l.strip() for l in tex.splitlines() if "\\RightLabel" in l]
    prefix = "\\RightLabel{\\scriptsize "
    assert line.startswith(prefix) and line.endswith("}")
    return line[len(prefix):-1]


@pytest.mark.parametrize("rule, latex", [
    ("fa", "fa"),                       # nothing to escape
    ("B_x", r"B\_x"),
    ("tr&fa", r"tr\&fa"),
    ("50%#1", r"50\%\#1"),
    ("β", r"$\beta$"),
    ("λη", r"$\lambda$$\eta$"),
    ("Φ", r"$\Phi$"),                   # a Greek capital with a command of its own
    ("Β", r"$\mathrm{B}$"),             # and one that looks like a Latin letter (capital beta)
    (">T", "$>$T"),                     # forward type raising
    ("<B×", r"$<$B$\times$"),
    ("B₂", "B$_{2}$"),
    ("¬I", r"$\neg$I"),
])
def test_a_rule_label_is_escaped(rule, latex):
    assert label(rule) == latex


def test_the_word_and_the_category_use_the_same_commands():
    tex = CCGDerivation.leaf("β_1", "S_β", Constant("john")).to_latex()
    assert r"\mbox{$\beta$\_1}" in tex
    assert r"S_\beta " in tex


def test_the_kits_own_reduction_label_is_a_command():
    tex = reduction_derivation(MSFLParser().parse("(λx. Human(x))(alice)")).to_latex()
    assert r"\RightLabel{\scriptsize $\beta$}" in tex
    assert "β" not in tex


@pytest.mark.skipif(shutil.which("pdflatex") is None, reason="pdflatex not installed")
def test_labels_compile_with_the_documented_preamble(tmp_path):
    leaf = CCGDerivation.leaf("Ωmega & β_1", "S_β", Constant("john"))
    steps = [reduction_derivation(MSFLParser().parse("(λx. Human(x))(alice)"))]
    for rule in ("B_x", "tr&fa", "50%#1", "λη", "Β", ">T", "<B×", "B₂", "¬I", "x^y~{z}\\"):
        steps.append(CCGDerivation.unary(rule, "NP", leaf, term=Constant("john")))
    (tmp_path / "t.tex").write_text(
        "\\documentclass{article}\\usepackage{bussproofs}\\pagestyle{empty}\n\\begin{document}\n"
        + "\n".join(step.to_latex() for step in steps) + "\n\\end{document}\n", encoding="utf-8")
    run = subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "t.tex"],
                         cwd=tmp_path, capture_output=True, timeout=60)
    assert run.returncode == 0, run.stdout.decode("utf-8", "replace")[-1500:]
