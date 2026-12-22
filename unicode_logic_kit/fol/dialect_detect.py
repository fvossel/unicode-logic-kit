"""Dialect detection for formula text — the single source of truth.

:func:`unicode_logic_kit.api.parse_any` auto-detects which surface syntax a
formula text is written in before parsing it. The detection ORDER is
load-bearing (a Prover9 formula also contains ``->`` which the unicode
ladder would half-read; SMT-LIB text is full of parentheses every other
grammar chokes on), so it lives here as one pure, importable, testable
function instead of an if-cascade buried in the facade. ``parse_any``
consumes exactly this candidate list; nothing else defines an order.

The detectors are deliberately cheap syntactic signals (regex hits), not
parsers: detection NOMINATES candidates in order, the real parsers then
accept or reject. A dialect that is not nominated is not tried, and the terminal
catch-all is the unicode mode ladder, which reads no other dialect's connectives. So the
signals of a dialect have to cover the vocabulary of its reader: every connective,
quantifier and constant that the reader knows and the unicode ladder does not. Text
that several dialects write alike (``P(a)``, ``p = q``) carries no signal and is
read by the ladder.

Signals (each with the concrete give-away it keys on):

* ``smtlib`` — an S-expression command head: ``(assert``,
  ``(declare-fun``, ``(declare-const``, ``(set-logic``, ``(define-fun``.
* ``tptp`` (annotated) — a role wrapper ``fof(`` / ``cnf(`` / ``tff(`` /
  ``thf(``.
* ``latex`` — a backslash command that
  :func:`~unicode_logic_kit.fol.latex_input.parse_latex` reads. The commands are taken
  from the tables of that reader, so one that is added there is a signal here. Any
  other backslash is none: the Lambek mode of the ladder writes a bare one.
* ``tptp_bare`` (ASCII only) — TPTP quantifier blocks ``![…]`` / ``?[…]``,
  the ASCII connectives ``=>``/``<=>``/``~``, or a defined word (``$true``, ``$less``)
  in front of the first quote.
* ``prover9`` (ASCII only) — ``->``/``<->``/``<-``, the word quantifiers
  ``all`` / ``exists``, ``&``/``|``, the comparisons ``!=`` / ``>=``, the constants
  ``$T`` / ``$F``, or a minus sign that can only be a negation or a unary minus (``-P(a)``,
  ``f(-a)``). ``x <-1`` is the comparison with a negative number, which the ladder reads,
  and ``<=`` alone is no signal: it is less-or-equal to Prover9 and an implication
  read from the right to TPTP, and nothing in the text says which.
* ``unicode`` — the kit's own surface syntax (mode ladder, classical
  first); always the last candidate. Non-ASCII text that carries none of
  the above signals goes STRAIGHT here — the two ASCII-only detectors are
  skipped because any unicode connective already disambiguates.
"""

import re
from typing import Tuple

from .latex_input import _CONTROL_SEQUENCES, _MULTI_TOKEN, _SPACING_LETTER

__all__ = ["detect_dialects", "DIALECT_SIGNALS"]


def _latex_signal() -> "re.Pattern[str]":
    """A backslash command some table of the LaTeX reader has, read as LaTeX reads it: a run of
    letters as a whole (``\\topic`` is not ``\\top``), or one character that is no letter."""
    commands = {rf"\{name}" for name in (*_CONTROL_SEQUENCES, *_SPACING_LETTER, "mathrm", "mathsf")}
    for source, _glyph in _MULTI_TOKEN:
        commands.update(re.findall(r"\\(?:[A-Za-z]+|[^A-Za-z])", source))
    commands.update((r"\_", r"\,", r"\;", r"\{"))
    words = sorted(command[1:] for command in commands if command[1:].isalpha())
    marks = sorted(command[1:] for command in commands if not command[1:].isalpha())
    return re.compile(rf"\\(?:(?:{'|'.join(words)})(?![A-Za-z])|[{re.escape(''.join(marks))}])")


_SMT_RE = re.compile(r"\(\s*(assert|declare-fun|declare-const|set-logic|define-fun)\b")
_TPTP_ANNOTATED_RE = re.compile(r"\b(fof|cnf|tff|thf)\s*\(")
_TPTP_BARE_RE = re.compile(r"(!\s*\[|\?\s*\[|=>|<=>|~)|^[^']*\$[a-z]")
_LATEX_RE = _latex_signal()
_PROVER9_RE = re.compile(
    r"(->|<->|<-(?!\s*\d))|(\ball\s)|(\bexists\s)|(&)|(\|)|(!=|>=)|(\$[TF]\b)"
    r"|(?:^|[-(,=<>+*/])\s*-\s*[A-Za-z(]")

#: (dialect name, signal regex, ascii_only) in nomination order — the
#: importable form of the table in the module docstring.
DIALECT_SIGNALS: Tuple[Tuple[str, "re.Pattern[str]", bool], ...] = (
    ("smtlib", _SMT_RE, False),
    ("tptp", _TPTP_ANNOTATED_RE, False),
    ("latex", _LATEX_RE, False),
    ("tptp_bare", _TPTP_BARE_RE, True),
    ("prover9", _PROVER9_RE, True),
)


def detect_dialects(text: str) -> Tuple[str, ...]:
    """The ORDERED dialect candidates for ``text``, ``"unicode"`` last.

    Pure and side-effect free: no parser runs. ``parse_any`` tries the
    returned candidates front to back and falls through on each parse
    failure, so the order here IS the facade's detection order. The result
    always ends in ``"unicode"`` and never contains duplicates.
    """
    is_ascii = text.isascii()
    candidates = [name for name, signal, ascii_only in DIALECT_SIGNALS
                  if (is_ascii or not ascii_only) and signal.search(text)]
    candidates.append("unicode")
    return tuple(candidates)
