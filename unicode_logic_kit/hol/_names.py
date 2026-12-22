r"""How a name of a formula reaches a target language: the one place, for every HOL writer.

A name of the kit is any string (``socrates``, ``Größe``, ``C++``, ``_sk0``, ``P(a)`` as the key of
an atom); a name of a target is not. Three rules decide what a writer may print, and every writer
of this package takes all three from here.

**Legal characters.** TPTP and Isabelle read ASCII only, so a name is transliterated first
(:func:`~unicode_logic_kit.fol._fol_nodes.constant_name_to_ascii`: a Greek letter by its name, any
other non-ASCII character as a ``uXXXX`` escape), and every character that is then no letter, digit
or underscore becomes an underscore (:func:`ascii_word`). ``str.isalnum()`` is not that rule: it
is true of ``ö``. What may stand first and last depends on the target:

* a TPTP functor is a *lower word*, a lower-case letter first (:func:`lower_word`); Lean reads
  the same words;
* an Isabelle identifier has a letter first and no underscore last (:func:`isabelle_word`).
  ``Pure/name.ML`` calls a name that ends in an underscore *internal* and refuses it in a term
  (``Bad name: "r_"``) and as a binder.

**Reserved words.** No symbol of a formula takes a name that the target, or the text of the
writer itself, gives a meaning to: the words of the syntax
(:data:`~unicode_logic_kit.hol._isabelle_words.ISABELLE_WORDS`,
:data:`~unicode_logic_kit.hol._lean_words.LEAN_WORDS`), the constants of HOL that the writers
print themselves (:data:`HOL_CONSTANTS`), and the vocabulary of an embedding, which each writer
passes on. A symbol whose word is reserved gets a numbered variant (``open_2``, ``r_2``), never an
underscore at the end.

**Distinct symbols stay distinct.** None of the words above is injective (``Ab`` and ``ab``, ``θ``
and ``theta``, ``a b`` and ``a_b`` share one). :class:`NamePool` names the symbols of ONE text
together: a symbol is identified by a key that says everything that tells it apart (its kind, its
name and, for a predicate or a function, its arity), and two keys never get one name. A
declaration and every use of a symbol ask the pool with the same key, so they agree.

A string literal of Isabelle (:func:`isabelle_string`) may hold any printable ASCII character, so
there a name is written with an escape that is injective and needs no pool.
"""

import re
from typing import Dict, FrozenSet, Hashable, Iterable, Optional, Set

from ..fol._fol_nodes import constant_name_to_ascii
from ..fol._symbol_names import dedupe
from ._isabelle_words import ISABELLE_WORDS

__all__ = ["HOL_CONSTANTS", "ISABELLE_RESERVED", "ascii_word", "lower_word", "isabelle_word",
           "isabelle_lower_word", "is_isabelle_identifier", "is_isabelle_theory_name",
           "isabelle_string", "comment_text", "NamePool"]

#: The constants of HOL that the text of an Isabelle writer names itself: ``$true`` / ``$false``,
#: the cardinality of a set and its finiteness, a map between two sets, the closure of a relation.
#: ``consts card :: …`` in the theory would hide HOL's ``card`` from the writer's own text.
HOL_CONSTANTS: FrozenSet[str] = frozenset(
    {"True", "False", "card", "finite", "inj_on", "bij_betw", "rtranclp"})

#: The names no symbol of a formula has in any Isabelle theory of the kit: HOL's own constants
#: that the writers print, and the words of Isabelle's syntax (``open``, ``o``, ``ML_file``).
ISABELLE_RESERVED: FrozenSet[str] = HOL_CONSTANTS | ISABELLE_WORDS

#: The word of a symbol that is written with glyphs only: the arithmetic and comparison signs
#: would otherwise all be the same underscore.
_GLYPH_WORDS = {
    "+": "plus", "-": "minus", "*": "times", "/": "divide",
    "=": "feq", "≠": "fneq", "<": "flt", ">": "fgt", "≤": "fle", "≥": "fge",
    "⊥": "bottom", "⊤": "top",
}

_ISABELLE_IDENTIFIER = re.compile(r"[A-Za-z](?:[A-Za-z0-9_']*[A-Za-z0-9'])?\Z")


def ascii_word(name: str) -> str:
    """``name`` in the characters ``[A-Za-z0-9_]``: transliterated, every other character an
    underscore. NOT injective, and not yet an identifier of any target (it may be empty, or start
    with a digit)."""
    return "".join(c if (c.isascii() and c.isalnum()) or c == "_" else "_"
                   for c in constant_name_to_ascii(str(name)))


def lower_word(name: str, lead: str = "p") -> str:
    """The TPTP lower word (``[a-z][A-Za-z0-9_]*``) of ``name``; NOT injective.

    A name whose word starts with a digit or an underscore (``2008``, ``-3``, ``_sk0``), and the
    empty name, get ``lead`` in front; the first letter is lower-case, because an upper-case one
    makes a TPTP token a variable.
    """
    word = ascii_word(name)
    if not word[:1].isalpha():
        word = lead + word
    return word[:1].lower() + word[1:]


def isabelle_word(name: str, lead: str = "p") -> str:
    """The Isabelle identifier of ``name``, its case kept; NOT injective.

    A letter first (``lead`` in front of a word that starts with none) and no underscore last:
    ``P(a)`` is ``P_a``, ``C++`` is ``C``, ``_sk0`` is ``p_sk0``. A name that is one arithmetic
    or comparison sign has a word of its own (``+`` is ``plus``).
    """
    word = _GLYPH_WORDS.get(name) or ascii_word(name)
    if not word[:1].isalpha():
        word = lead + word
    return word.rstrip("_")


def isabelle_lower_word(name: str, lead: str = "p") -> str:
    """:func:`isabelle_word` with a lower-case first letter, the spelling the first-order and
    modal writers give a declared symbol."""
    word = isabelle_word(name, lead)
    return word[:1].lower() + word[1:]


def is_isabelle_identifier(name: str) -> bool:
    """Whether ``name`` is an Isabelle identifier as it stands: an ASCII letter, then ASCII
    letters, digits, underscores and apostrophes, and no underscore at the end."""
    return _ISABELLE_IDENTIFIER.match(name) is not None


def is_isabelle_theory_name(name: str) -> bool:
    """Whether a theory can be called ``name``: an identifier (without an apostrophe, since the
    name is also the name of the file) that is no word of Isabelle's syntax."""
    return is_isabelle_identifier(name) and "'" not in name and name not in ISABELLE_WORDS


def isabelle_string(text: str) -> str:
    r"""``text`` as a string literal of HOL, ``''…''``, injectively.

    HOL reads the printable ASCII characters in a literal, except the quote that ends it and the
    backslash that starts an Isabelle symbol; it refuses every other character (``ö``). Each of
    those is written as its code point in braces, ``{u00f6}``, and so is the opening brace itself,
    so two different texts are always two different literals and no name has to be refused.
    """
    return "''" + "".join(
        c if " " <= c <= "~" and c not in "'\\{" else "{u%04x}" % ord(c) for c in text) + "''"


def comment_text(text: str) -> str:
    """``text`` (a formula, as a rule) for a comment of a theory or of a TPTP problem: on one line,
    and without the two pairs of signs that open and close an Isabelle comment, which a name in
    quotes may hold."""
    return " ".join(text.splitlines()).replace("(*", "( *").replace("*)", "* )")


class NamePool:
    """The names of the symbols of ONE text: distinct symbols, distinct names, none reserved.

    A symbol is any hashable key that says everything that tells it apart, for example
    ``("predicate", "P", 2)``: one name used as a predicate and as a constant, or at two arities, is
    two symbols. ``reserved`` are the names no symbol takes (see the module docstring).
    """

    def __init__(self, reserved: Iterable[str] = ()):
        #: Every name that is taken, the reserved ones included. A resolver of the bound variables
        #: may share this very set, so that a binder keeps clear of the symbols named later, too.
        self.used: Set[str] = set(reserved)
        self._names: Dict[Hashable, str] = {}

    def __contains__(self, key: Hashable) -> bool:
        return key in self._names

    def name(self, key: Hashable, stem: str) -> str:
        """The name of the symbol ``key``: ``stem``, or the first of ``stem_2``, ``stem_3``, …
        that is free, when the symbol is asked for the first time; the same name ever after."""
        found: Optional[str] = self._names.get(key)
        if found is None:
            found = self._names[key] = dedupe(stem, self.used)
        return found
