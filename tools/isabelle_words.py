"""Print the words of Isabelle's syntax that the kit's Isabelle writers must never use as a name.

The words are read off a local Isabelle, from a theory that imports what every theory of the
kit's writers imports: ``Main`` (the build session of
:func:`~unicode_logic_kit.hol.isabelle_runner.check_theory` holds no other). They are the
keywords of the outer syntax (the commands, and minor keywords such as ``open``, ``where`` and
``fixes``) and the delimiters of the inner syntax (``o``, ``O``, ``if``, ``of``, ``THE``, ...),
each restricted to the shape of an identifier, since no other word can be a name. The output
is the word list of ``unicode_logic_kit/hol/_isabelle_words.py``; regenerate it for a new
Isabelle release::

    UFK_ISABELLE_HOME=/path/to/Isabelle python tools/isabelle_words.py > words.txt

A name that is one of these words breaks the theory: an outer keyword ends the declaration it
stands in (``consts ML_file :: …`` reads as the command ``ML_file``), and an inner delimiter is
not an identifier inside a term (``∀o. …`` does not parse).
"""

import os
import re
import sys
import tempfile
import uuid

from unicode_logic_kit.hol.isabelle_runner import _cygpath, check_theory, find_isabelle

IMPORTS = ("Main",)
IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_']*\Z")

# The ML block writes both lists to a file: the build output keeps only the tail of a long
# message, so a file is how the whole of them leaves Isabelle. Inside a build a message carries
# its markup (YXML), which is stripped off the grammar's text.
ML = r"""
ML \<open>
let
  val thy = @{theory};
  val kws = Thy_Header.get_keywords thy;
  val outer = Scan.dest_lexicon (Keyword.minor_keywords kws) @
              Scan.dest_lexicon (Keyword.major_keywords kws);
  val lines = Unsynchronized.ref ([] : string list);
  val _ = Unsynchronized.setmp Private_Output.writeln_fn
            (fn ss => lines := XML.content_of (YXML.parse_body (implode ss)) :: ! lines)
            (fn () => Syntax.print_gram (Proof_Context.syntax_of @{context})) ();
in
  File.write (Path.explode "{out}")
    ("UFK-OUTER " ^ space_implode " " outer ^ "\nUFK-GRAM\n" ^ space_implode "\n" (rev (! lines)))
end
\<close>
"""


def words(text: str):
    """The identifier-shaped outer keywords and inner delimiters in the file ``text``."""
    outer_line = re.search(r"UFK-OUTER (.*)", text).group(1)
    lexicon = text[text.index("lexicon:"):]
    lexicon = lexicon[:lexicon.index("prods:")] if "prods:" in lexicon else lexicon
    outer = {w for w in outer_line.split() if IDENTIFIER.match(w)}
    inner = {w for w in re.findall(r'"([^"]*)"', lexicon) if IDENTIFIER.match(w)}
    return outer, inner


def main() -> int:
    install = find_isabelle()
    if install is None:
        print("no Isabelle found: set UFK_ISABELLE_HOME", file=sys.stderr)
        return 2
    with tempfile.TemporaryDirectory() as work:
        out = os.path.join(work, "words.txt")
        out_posix = _cygpath(out) if install.is_windows else out
        name = "W" + uuid.uuid4().hex[:8]
        text = (f"theory {name}\n  imports {' '.join(IMPORTS)}\nbegin\n"
                f"{ML.replace('{out}', out_posix)}\nend\n")
        result = check_theory(text, name, install=install, session_timeout=900)
        if not result.ok or not os.path.exists(out):
            print(result.output, file=sys.stderr)
            return 1
        with open(out, encoding="utf-8", errors="replace") as handle:
            outer, inner = words(handle.read())
    print(f"# {install}, imports {' '.join(IMPORTS)}: "
          f"{len(outer)} outer keywords, {len(inner)} inner delimiters")
    for word in sorted(outer | inner):
        print(word)
    return 0


if __name__ == "__main__":
    sys.exit(main())
