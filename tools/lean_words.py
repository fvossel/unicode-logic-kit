"""Print the words of Lean 4's syntax that the kit's Lean writer must never use as a name.

A file of :mod:`unicode_logic_kit.hol.lean` imports nothing, so its token table holds the tokens of
the parsers that are built into Lean and those that the ``Init`` library declares. A token that
has the shape of an identifier (``example``, ``export``, ``repeat``) is no name: ``axiom example :
Ind → Prop`` does not parse. The words are read off the SOURCES that every Lean toolchain ships
(``src/lean``), so Lean itself is not run:

* in ``Lean/Parser``, the string literals of the parser definitions (``leading_parser "example "``);
* in ``Init``, the string literals of the ``syntax``, ``macro`` and ``notation`` commands
  (``syntax "seal " (ppSpace ident)+ : command``).

A word that a parser reads WITHOUT reserving it is left out: ``nonReservedSymbol "rec"``, ``&"only"``,
and the first word of a rule of a category that is declared with ``behavior := both`` or
``symbol`` (``tactic``, ``conv``, ``attr``, …), which Lean marks as not reserved. In doubt a word
is kept: a name that is renamed without need is still a name.

The output is the word list of ``unicode_logic_kit/hol/_lean_words.py``; give several toolchains
to get the union of their words, and regenerate the list for a new Lean release::

    python tools/lean_words.py ~/.elan/toolchains/*/ > words.txt
"""

import os
import re
import sys
from typing import Iterator, List, Set, Tuple

IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\Z")
LITERAL = re.compile(r'"((?:[^"\\]|\\.)*)"')

#: What stands in front of a literal that is no reserved token of the parser it occurs in: the name
#: of a node kind, an error message, a symbol that is explicitly not reserved, a default value.
NOT_A_TOKEN = re.compile(
    r"(nonReservedSymbol|nodeWithAntiquot|mkAntiquot|mkAtomicInfo|check[A-Z]\w*|mkError\w*|"
    r"mkUnexpected\w*|throw\w*|identEq|unreachable!|panic!|String :=|&)\s*\(?\s*$")

#: The commands of ``Init`` that add tokens, and the categories whose first word is not reserved
#: although no ``declare_syntax_cat`` says so (they are built in).
COMMAND = re.compile(
    r"(?:@\[[^\]]*\]\s*)*(?:(?:public|scoped|local|private|meta)\s+)*"
    r"(syntax|macro|notation|infixl|infixr|infix|prefix|postfix)\b")
BUILT_IN_UNRESERVED = {"tactic", "attr", "prio", "prec"}
UNRESERVED_CATEGORY = re.compile(r"declare_syntax_cat\s+(\w+)\s*\(behavior\s*:=\s*(?:both|symbol)\)")


def without_comments(text: str) -> str:
    """``text`` without its line comments and (nested) block comments; literals stay."""
    out: List[str] = []
    depth = i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            match = LITERAL.match(text, i)
            end = match.end() if match else i + 1
            out.append(text[i:end])
            i = end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def declarations(root: str, folder: str) -> Iterator[str]:
    """The top-level declarations of every file below ``folder``, without comments."""
    for path, _, names in os.walk(os.path.join(root, *folder.split("/"))):
        for name in sorted(names):
            if name.endswith(".lean"):
                with open(os.path.join(path, name), encoding="utf-8") as handle:
                    yield from re.split(r"\n(?=\S)", without_comments(handle.read()))


def literals(text: str) -> Iterator[Tuple[str, str]]:
    """``(what stands before it, the literal without its spaces)`` for every literal of ``text``."""
    for match in LITERAL.finditer(text):
        yield text[:match.start()], match.group(1).strip()


def words(root: str) -> Set[str]:
    """The identifier-shaped reserved tokens in the sources ``root`` (a ``src/lean`` folder)."""
    found: Set[str] = set()
    for block in declarations(root, "Lean/Parser"):
        if re.search(r"leading_parser|trailing_parser|Parser\b", block):
            found.update(word for before, word in literals(block)
                         if not NOT_A_TOKEN.search(before))
    init = list(declarations(root, "Init"))
    unreserved = BUILT_IN_UNRESERVED | {m.group(1) for block in init
                                        for m in [UNRESERVED_CATEGORY.match(block)] if m}
    for block in init:
        command = COMMAND.match(block)
        if command is None:
            continue
        if command.group(1) == "macro":         # its right-hand side is a term, not a rule
            block = block.split("=>")[0]
        category = re.search(r":\s*(\w+)\s*$", block.strip())
        for before, word in literals(block):
            first = '"' not in before
            if NOT_A_TOKEN.search(before) or (
                    first and category and category.group(1) in unreserved):
                continue
            found.add(word)
    return {word for word in found if IDENTIFIER.match(word) and word != "_"}


def main(toolchains: List[str]) -> int:
    if not toolchains:
        print("usage: python tools/lean_words.py TOOLCHAIN_DIRECTORY...", file=sys.stderr)
        return 2
    found: Set[str] = set()
    for toolchain in toolchains:
        root = os.path.join(toolchain, "src", "lean")
        if not os.path.isdir(os.path.join(root, "Init")):
            print(f"no Lean sources below {root}", file=sys.stderr)
            return 1
        found |= words(root)
    names = ", ".join(os.path.basename(os.path.normpath(t)) for t in toolchains)
    print(f"# {names}: {len(found)} words")
    for word in sorted(found):
        print(word)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
