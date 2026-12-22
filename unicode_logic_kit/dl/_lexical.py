"""The lexical rules the readers and writers of this package share.

The OWL 2 Functional-Style and Manchester readers and the glyph reader are three
grammars, but what a comment is, what a natural number is and which token names no
entity at all are one question each, so the answers are here and nowhere else.
"""

from typing import Container, Optional

__all__ = ["COMMENT_START", "end_of_comment", "end_of_word", "natural_number", "is_node_id"]

#: The character that opens a comment. In both W3C syntaxes (OWL 2 Structural
#: Specification §2.1, Manchester Syntax §2) a comment may stand wherever white
#: space may, that is between two terminals and never inside one. No name without
#: angle brackets has a ``#`` in it, so a ``#`` also ENDS a bare word; inside
#: ``<...>`` and inside a quoted string it is an ordinary character.
COMMENT_START = "#"


def end_of_comment(text: str, start: int) -> int:
    """The position after the comment that opens at ``start``: the next line feed or
    carriage return, or the end of ``text``."""
    end = start
    while end < len(text) and text[end] not in "\n\r":
        end += 1
    return end


def end_of_word(text: str, start: int, structural: Container[str]) -> int:
    """The position after the bare word that starts at ``start``: it runs to white space,
    to a ``structural`` character or to a comment.

    A full IRI that was left without its angle brackets (``http://x.org/y#A``) is a word
    of neither W3C grammar, but the readers take it for the IRI, so a ``#`` behind a
    ``://`` belongs to the word. No text of either grammar is read differently for it.
    """
    end = start
    while end < len(text):
        ch = text[end]
        if ch.isspace() or ch in structural:
            break
        if ch == COMMENT_START and "://" not in text[start:end]:
            break
        end += 1
    return end


def natural_number(word: str) -> Optional[int]:
    """The number ``word`` spells when it is a ``nonNegativeInteger`` token, else ``None``.

    The token is a run of the digits 0 to 9. ``str.isdigit`` alone is a wider test: it
    is true for a superscript two, which ``int`` refuses with an error of its own, and
    for the digits of other scripts, which ``int`` reads. A run longer than Python
    converts (``sys.get_int_max_str_digits``) is ``None`` as well, so a caller reports
    it in its own words.
    """
    if not (word.isascii() and word.isdigit()):
        return None
    try:
        return int(word)
    except ValueError:
        return None


def is_node_id(name: str) -> bool:
    """True iff ``name`` is spelled like a node ID, ``_:x``: the label of an ANONYMOUS
    individual. It says "some individual", so it is the name of nothing, and reading it
    as a named individual, a class or a property changes what the text says."""
    return name.startswith("_:")
