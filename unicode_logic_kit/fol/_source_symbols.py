"""One symbol of a foreign text is one kit symbol: the check the readers share.

A reader that turns TPTP, QMLTP or Prolog text into the kit's AST gives every symbol of
the text a kit name, and two things can go wrong on the way that no parse error shows:

* **Two symbols become one.** The kit spells a predicate (and a sort) with an upper-case
  first letter and these languages with a lower-case one, so a reader capitalises the
  first letter. ``foo`` and ``'Foo'`` are two different words of the source, and both
  become ``Foo``: ``foo(a) & ~'Foo'(a)``, which has a model, would be read as
  ``Foo(a) ∧ ¬Foo(a)``, which has none.
* **An uninterpreted symbol becomes an interpreted one.** Quoting makes any text a name,
  and a few names mean something to the AST: the six comparisons ``= ≠ < > ≤ ≥``, the four
  arithmetic functions ``+ - * /``, the two truth constants (``$true``, ``$false``,
  ``⊤``, ``⊥`` as propositions) and TPTP's own types (``$i``, ``$o``, ...). The quoted ``'='`` of a text is an ordinary binary
  predicate, for which ``~'='(a,a)`` has a model.

:class:`SourceSymbols` is the one place that folds a name and refuses both by name. One
instance is the record of ONE text (a formula, or a whole problem with everything it
includes): two spellings that never meet in one text are never compared.

This is the counterpart, for the way in, of the collision check that
:mod:`unicode_logic_kit.fol._tptp_symbols` runs on the way out.
"""

from typing import Dict, Tuple, Type

from ._tptp_symbols import TPTP_BOOLEAN_CONSTANTS, TRUTH_GLYPH_ATOMS
from .nodes import Atom, Function

__all__ = ["SourceSymbols", "capitalise_first"]

#: The predicate names the AST reads as a comparison, whatever text they came from.
_COMPARISONS = frozenset(Atom.INFIX_PREDS_P9)

#: The function names the AST reads as arithmetic.
_ARITHMETIC = frozenset(Function.TPTP_ARITH_OPS)

#: The names a NULLARY atom may not have if it is to be a propositional letter.
_TRUTH_CONSTANTS = TPTP_BOOLEAN_CONSTANTS | frozenset(TRUTH_GLYPH_ATOMS)


def capitalise_first(name: str) -> str:
    """The kit spelling of a predicate or sort: the first letter capitalised, the rest kept."""
    return name[:1].upper() + name[1:] if name else name


class SourceSymbols:
    """The symbols of one text, each with the kit name it is read as.

    Args:
        language: the name of the source language, for the messages.
        error: the exception class the reader refuses a text with; called with the message.
    """

    def __init__(self, language: str, error: Type[Exception]):
        self._language = language
        self._error = error
        self._read_as: Dict[str, Tuple[str, str]] = {}   # kit name -> (kind, source name)

    def predicate(self, name: str, arity: int) -> str:
        """The kit name of the predicate (a proposition when ``arity`` is 0) that the text
        calls ``name``: the name itself, without the quotes the text may have written."""
        if name in _COMPARISONS:
            raise self._interpreted("predicate", name, "the comparison")
        if arity == 0 and name in _TRUTH_CONSTANTS:
            raise self._interpreted("proposition", name, "the truth constant")
        return self._capitalised("predicate" if arity else "proposition", name)

    def sort(self, name: str) -> str:
        """The kit name of the sort the text calls ``name``. A sort of the kit is the guard
        predicate of its name, so sorts and predicates are compared with each other."""
        if name.startswith("$"):
            raise self._interpreted("sort", name, f"a word of {self._language} itself,")
        return self._capitalised("sort", name)

    def function(self, name: str) -> str:
        """The kit name of the function the text calls ``name``: the same name (the case of
        a function or constant is never changed, so two of them cannot become one)."""
        if name in _ARITHMETIC:
            raise self._interpreted("function", name, "the arithmetic function")
        return name

    def spellings(self) -> Dict[str, str]:
        """For every predicate and sort read so far, the kit name -> the name the text uses."""
        return {kit: source for kit, (_kind, source) in self._read_as.items()}

    def _capitalised(self, kind: str, name: str) -> str:
        kit = capitalise_first(name)
        first_kind, first = self._read_as.setdefault(kit, (kind, name))
        if first != name:
            raise self._error(
                f"SYNTAX_ERROR: the {self._language} {first_kind} {first!r} and the "
                f"{kind} {name!r} are different symbols that differ only by the case of the "
                f"first letter, and this reader capitalises the first letter of a predicate "
                f"or sort: both would become {kit!r}, and the text would be read with one "
                f"symbol where {self._language} has two. Rename one of them.")
        return kit

    def _interpreted(self, kind: str, name: str, meaning: str) -> Exception:
        return self._error(
            f"SYNTAX_ERROR: the quoted {self._language} name {name!r} is an ordinary {kind} "
            f"of the text, with no meaning of its own, and the kit reads that name as "
            f"{meaning} {name!r}: refusing to give an uninterpreted symbol a meaning the "
            f"text does not give it. Rename the {kind}.")
