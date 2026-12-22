"""Machine-readable syntax specification, served over MCP.

An LLM writing formulas for this kit needs the rules it is about to break —
and it needs them AT THE MOMENT it breaks them, not buried in a system
prompt it saw ten thousand tokens ago. This module is the retrievable form
of the kit's surface syntax: naming conventions, operator precedence,
dialect selection, the counting quantifier, and the documented failure modes
of LLM-generated formulas, each as a small JSON payload the model can fetch
by topic when a parse fails.

**The spec cannot drift from the parser.** Every ``EXAMPLES`` entry names the
dialect it is written in and what it must render back as, and
``tests/test_syntax_spec.py`` parses every single one and compares. The rules
that are stated as data are held to the parser the same way: the operator
levels by parsing every pair of operators of every dialect, the TBox and ABox
row forms by building each of them. A rule here that the parser does not
actually implement is therefore a failing test, not a lie an agent discovers
at 3am. Wherever a fact is already derivable from live kit objects (the
dialect signal table, the parser mode ladder, the chemical vocabulary), it is
READ from them rather than restated.

The intended loop is: generate → parse fails → the error names a topic →
``syntax_spec(topic=...)`` → regenerate. That closes the correction loop
without inflating every prompt with the full grammar, which matters when the
generating model is a local vLLM deployment paying for every prompt token on
every one of thousands of classes.
"""

from typing import Dict, List, Optional

__all__ = ["syntax_spec", "SPEC_TOPICS", "EXAMPLES", "DL_EXAMPLES"]

SPEC_TOPICS = (
    "overview", "naming", "dialects", "operators", "quantifiers",
    "counting", "chemistry", "description-logic", "errors",
)

#: (label, dialect, source text, expected unicode rendering). The single
#: source of truth for every example shown in any topic below — the test
#: module parses each one, so an example can never quietly go stale.
EXAMPLES = (
    ("variable-vs-constant", "fol", "P(x) ∧ P(alice)", "P(x) ∧ P(alice)"),
    ("function-term", "fol", "P(f(x))", "P(f(x))"),
    ("equality", "fol", "alice = bob", "alice = bob"),
    ("non-ascii-letter", "fol", "LostTo(x, świątek)", "LostTo(x, świątek)"),
    ("underscore-continuation", "fol", "Sibling(dani_Shapiro, family_History)",
     "Sibling(dani_Shapiro, family_History)"),
    ("digit-leading-name", "fol", "Hosted(beijing, 2008SummerOlympics)",
     "Hosted(beijing, 2008SummerOlympics)"),
    ("caseless-script-is-term-valued", "fol", "P(中文)", "P(中文)"),
    ("greek-is-a-constant-not-a-name", "fol", "P(α)", "P(α)"),
    ("quoted-constant", "fol", "P('k2') ∧ Q('John Doe') ∧ R('Alice')",
     "P('k2') ∧ Q('John Doe') ∧ R('Alice')"),
    ("quoted-constant-with-an-escape", "fol", r"P('it\'s') ∧ Q('a\\b')",
     r"P('it\'s') ∧ Q('a\\b')"),
    ("quoted-constant-that-needs-no-quotes", "fol", "P('socrates')",
     "P(socrates)"),
    ("quoted-sorted-constant", "msfol", "P('k2':Mountain)", "P('k2':Mountain)"),
    ("universal", "fol", "∀x (Dog(x) → Animal(x))", "∀x (Dog(x) → Animal(x))"),
    ("existential", "fol", "∃x (Dog(x) ∧ Black(x))", "∃x (Dog(x) ∧ Black(x))"),
    ("counting", "fol", "∃≥40 x Carbon(x)", "∃≥40 x Carbon(x)"),
    ("counting-exact", "fol", "∃=2 x Ring(x)", "∃=2 x Ring(x)"),
    ("sorted-quantifier", "msfol", "∀x:Person Mortal(x)", "∀x:Person Mortal(x)"),
    ("tptp-annotated", "tptp", "fof(a1, axiom, ![X]: (p(X) => q(X))).",
     "∀x (P(x) → Q(x))"),
    ("tptp-bare", "tptp_bare", "![X]: (p(X) => q(X))", "∀x (P(x) → Q(x))"),
    ("tptp-lowercase-predicates", "tptp_bare", "c(A1) & o(A2) & bDOUBLE(A1,A2)",
     "C(a1) ∧ O(a2) ∧ BDOUBLE(a1, a2)"),
    ("tptp-quoted-name", "tptp_bare", "'1,2-diacyl-sn-glycero-3-phosphocholine'",
     "1,2-diacyl-sn-glycero-3-phosphocholine"),
    ("tptp-biimplication-precedence", "tptp_bare", "p <=> a & b", "P ↔ A ∧ B"),
    ("latex", "latex", r"\forall x (P(x) \rightarrow Q(x))", "∀x (P(x) → Q(x))"),
    ("prover9", "prover9", "all X (P(X) -> Q(X))", "∀x (P(x) → Q(x))"),
    ("modal", "modal", "□(P → ◇Q)", "□(P → ◇Q)"),
)


def _examples(*labels: str) -> List[dict]:
    by_label = {label: (dialect, text, rendering)
                for label, dialect, text, rendering in EXAMPLES}
    out = []
    for label in labels:
        dialect, text, rendering = by_label[label]
        out.append({"label": label, "dialect": dialect, "input": text,
                    "renders_as": rendering})
    return out


#: (label, syntax, source text, expected unicode rendering) for the
#: description-logic topic's own examples — kept SEPARATE from
#: :data:`EXAMPLES` above because those are all self-checked (by whichever
#: test module owns that job) via ``api.parse_any``, which has no dialect for
#: ALC concept text or OWL Manchester Syntax (see
#: :mod:`unicode_logic_kit.dl.parser` / :mod:`unicode_logic_kit.dl.owl_manchester`
#: — two wholly separate, non-FOL grammars). Verifying these instead needs
#: ``dl.parse_concept``/``dl.parse_manchester`` directly (``syntax`` here
#: selects which one), the same "spec cannot drift from the parser"
#: guarantee via the CORRECT grammar rather than silently reusing the wrong
#: one — see ``tests/test_mcp_server.py``'s own description-logic-topic test
#: for that check.
DL_EXAMPLES = (
    ("alc-and-exists", "alc", "Person ⊓ ∃hasChild.Doctor",
     "Person ⊓ ∃hasChild.Doctor"),
    ("alc-negated-conjunction", "alc", "¬(A ⊓ B)", "¬(A ⊓ B)"),
    ("manchester-and-some", "manchester", "Person and hasChild some Doctor",
     "Person ⊓ ∃hasChild.Doctor"),
    ("manchester-only", "manchester", "hasChild only Doctor", "∀hasChild.Doctor"),
    ("manchester-number-restriction", "manchester", "hasChild min 2 Person",
     "≥2 hasChild.Person"),
    ("manchester-thing-nothing", "manchester", "owl:Thing and not owl:Nothing",
     "⊤ ⊓ ¬⊥"),
)


def _dl_examples(*labels: str) -> List[dict]:
    by_label = {label: (syntax, text, rendering)
                for label, syntax, text, rendering in DL_EXAMPLES}
    out = []
    for label in labels:
        syntax, text, rendering = by_label[label]
        out.append({"label": label, "syntax": syntax, "input": text,
                    "renders_as": rendering})
    return out


def _overview() -> dict:
    from ..fol.dialect_detect import DIALECT_SIGNALS
    from ..api import _UNICODE_MODES

    return {
        "summary": (
            "Formulas are passed as plain text. The dialect is auto-detected "
            "unless you pass an explicit hint; detection nominates candidates "
            "in a fixed order and always falls back to the kit's own unicode "
            "surface syntax."),
        "dialects_in_detection_order": (
            [name for name, _signal, _ascii in DIALECT_SIGNALS] + ["unicode"]),
        "unicode_modes": [name for name, _kwargs in _UNICODE_MODES],
        "most_common_mistake": (
            "Assuming a lowercase name is a predicate. In the kit's OWN "
            "unicode syntax a single lowercase letter is a VARIABLE and a "
            "predicate must start uppercase — see topic 'naming', which also "
            "says how a constant of any such name is written, in single "
            "quotes ('a', 'Alice', 'John Doe'). In TPTP the "
            "convention is exactly inverted. If your vocabulary has lowercase "
            "predicate names (as chemical signatures do), write TPTP."),
        "topics": list(SPEC_TOPICS),
    }


def _naming() -> dict:
    return {
        "summary": (
            "The kit's unicode syntax decides a symbol's KIND from its shape, "
            "with no declaration needed. Getting this wrong is the single "
            "most common cause of a formula that parses into something other "
            "than what was meant, or fails to parse at all. The alphabet is "
            "not ASCII-only: any Unicode letter can open an identifier (Greek "
            "is the one carved-out exception — see 'greek_is_reserved' "
            "below), so every rule here is stated in terms of 'letter', never "
            "'a-z' or 'A-Z'."),
        "rules": [
            {"kind": "classification",
             "shape": "the identifier's FIRST character alone decides its "
                      "kind, and nothing else does: str.isupper() true on "
                      "that one character means predicate; anything else "
                      "means term-valued (variable/name/constant). This is "
                      "checked per-character on the running interpreter, so "
                      "it holds for every script, not just Latin.",
             "matches": ["Dog(x) — 'D' is upper-signalling, so PREDICATE",
                         "dog — 'd' is not, so term-valued"],
             "note": "A script with no upper/lower distinction at all — "
                     "Chinese, Arabic, Hebrew, Devanagari, and most others — "
                     "never satisfies str.isupper() for any of its letters, "
                     "so a bare identifier from such a script is ALWAYS "
                     "term-valued and can NEVER head an atom by itself. "
                     "There is no separate 'caseless' rule to memorise — "
                     "this is the ordinary classification rule applied "
                     "honestly to an alphabet with no case to signal with. "
                     "A predicate over a caseless-script domain still needs "
                     "an uppercase-first name from a script that HAS case."},
            {"kind": "variable",
             "shape": "one term-valued letter (any script, cased or "
                      "caseless), then optional trailing digits",
             "matches": ["x", "y", "a", "x1", "a1", "ś", "中"],
             "note": "'a1' is a VARIABLE, not a constant — digits do not "
                     "change the kind. This is unchanged from a plain-ASCII "
                     "reading of the rule; only the letter itself is no "
                     "longer restricted to 'a'-'z'. A CONSTANT with such a "
                     "name is written in single quotes ('a', 'a1') — see "
                     "'quoted_constant'."},
            {"kind": "constant",
             "shape": "term-valued, at least two letters (any script) with "
                      "one not first — OR one-or-more ASCII digits then a "
                      "letter, then more of the same",
             "matches": ["alice", "rex", "socrates", "中文", "świątek",
                         "dani_Shapiro", "2008SummerOlympics"],
             "note": "A digit-leading identifier ('2008SummerOlympics') is "
                     "ALWAYS term-valued, never a predicate — digits carry "
                     "no case to signal predicate-hood with. It is also "
                     "never confused with a number: '2008' alone still "
                     "lexes as NUMBER, only a trailing LETTER pulls a token "
                     "into this class. From the second character on, an "
                     "underscore is legal ('dani_Shapiro') — but never as "
                     "the FIRST character of any identifier ('_foo' is a "
                     "NamingError)."},
            {"kind": "quoted_constant",
             "shape": "a constant whose name is one letter (or one letter "
                      "and digits), starts upper-case, or holds a space or "
                      "punctuation is written in single quotes. The text "
                      "between the quotes is the name, exactly. Inside, a "
                      "quote is written \\' and a backslash \\\\; no other "
                      "escape exists, and '' (no name) is a syntax error.",
             "matches": ["'a'", "'k2'", "'Alice'", "'G-910'", "'C++'",
                         "'John Doe'", "'1,2-diacyl'", "'it\\'s'"],
             "note": "Without quotes k2 is a VARIABLE and Alice is no "
                     "constant, so a constant of such a name MUST be "
                     "quoted: 'k2' is the constant named k2. A name that "
                     "reads as a constant bare may be quoted too, and is the "
                     "same constant ('socrates' and socrates). A quoted "
                     "constant stands where a constant stands, as an "
                     "argument or an operand; in a many-sorted dialect "
                     "(msfol, msfl) a constant always carries its sort, "
                     "'k2':Mountain. A predicate, a function name, a "
                     "variable, a sort, an agent and a nominal have NO "
                     "quoted form: 'Foo'(x) is a syntax error. Close every "
                     "quote you open: P('x) ∧ Q(y') is read as the one "
                     "atom P of the single constant named x) ∧ Q(y. Write "
                     "such a formula in the Unicode syntax, not in LaTeX: "
                     "the LaTeX reader refuses a quote."},
            {"kind": "predicate",
             "shape": "one uppercase-signalling letter (str.isupper() true), "
                      "then letters, digits and underscores — never an "
                      "underscore or a digit first",
             "matches": ["P", "Dog", "PRED", "HasBond", "Has_bond", "Ś"],
             "note": "'p(x)' does NOT parse as a predicate application in "
                     "the unicode dialect, and neither does a caseless-"
                     "script identifier standing alone ('中文(x)' is a "
                     "Function term, not a complete formula) — see "
                     "'classification' above."},
            {"kind": "function", "shape": "a term-valued name applied to arguments",
             "matches": ["f(x)", "mother(alice)", "2008SummerOlympics(x)"],
             "note": "A term-valued name followed by '(' is a function term; "
                     "the same name standing alone is a variable or "
                     "constant."},
        ],
        "greek_is_reserved": (
            "Plain Unicode-letter widening does NOT extend to Greek and "
            "Coptic (U+0370-U+03FF) or Greek Extended (U+1F00-U+1FFF): "
            "'λ' opens a lambda term and 'μ' opens a measure term "
            "regardless of position, and the plain lowercase Greek run "
            "(αβγδεζηθικνξοπρστυφχψω) is a CONSTANT in its own right rather "
            "than a letter eligible to start a multi-letter NAME or a "
            "predicate — 'P(α)' parses α as one Constant, not as if it "
            "were an ordinary term-valued letter. Greek UPPERCASE is not "
            "eligible for predicate position either: it is excluded from "
            "the widened classes entirely, not merely redirected, so 'Ω(x)' "
            "is a NamingError, not a predicate application. If your "
            "vocabulary needs a genuinely Greek-named predicate or "
            "function, spell it in a different script."),
        "tptp_convention_is_inverted": (
            "In TPTP, lowercase is a predicate/function and UPPERCASE is a "
            "variable: 'p(X)' means predicate p applied to variable X. On "
            "import the kit normalises to its own convention, so TPTP 'c(A1)' "
            "becomes 'C(a1)'. This is a faithful, injective renaming — but "
            "expect the case to flip when you read a formula back."),
        "examples": _examples("variable-vs-constant", "function-term",
                              "equality", "non-ascii-letter",
                              "underscore-continuation", "digit-leading-name",
                              "caseless-script-is-term-valued",
                              "greek-is-a-constant-not-a-name",
                              "quoted-constant",
                              "quoted-constant-with-an-escape",
                              "quoted-constant-that-needs-no-quotes",
                              "quoted-sorted-constant",
                              "tptp-lowercase-predicates"),
    }


def _dialects() -> dict:
    from ..fol.dialect_detect import DIALECT_SIGNALS

    notes = {
        "smtlib": "SMT-LIB 2 assertions; multiple asserts fold into their "
                  "conjunction.",
        "tptp": "Annotated TPTP (fof/cnf/tff/thf). parse_formula handles ONE "
                "formula; use a problem loader for whole files.",
        "latex": "LaTeX math macros: every command the LaTeX reader knows "
                 "(\\forall, \\land, \\wedge, \\implies, \\neq, \\top, ...).",
        "tptp_bare": "A bare TPTP formula without the fof(...) wrapper: a "
                     "quantifier block ![X] / ?[X], one of =>, <=>, ~, or a "
                     "defined word ($true, $less). Nominated only for "
                     "pure-ASCII input.",
        "prover9": "Prover9/LADR syntax: all/exists, ->, <-, <->, &, |, !=, "
                   ">=, $T, $F, or a minus sign that is a negation. Nominated "
                   "only for pure-ASCII input.",
        "unicode": "The kit's own surface syntax — the fallback, and the only "
                   "one covering every logic family the kit supports.",
    }
    return {
        "summary": (
            "Detection is signal-based and ordered; each candidate is tried "
            "and a parse failure falls through to the next, so a wrong guess "
            "costs nothing but the fallback is always the unicode ladder."),
        "dialects": [
            {"name": name, "ascii_only": ascii_only,
             "signal_regex": signal.pattern, "note": notes.get(name, "")}
            for name, signal, ascii_only in DIALECT_SIGNALS
        ] + [{"name": "unicode", "ascii_only": False, "signal_regex": None,
              "note": notes["unicode"]}],
        "how_to_pin": (
            "Pass dialect=<name> to any tool to skip detection. Use this "
            "whenever you generate in a fixed target syntax — it turns a "
            "silent mis-detection into an explicit parse error."),
        "examples": _examples("tptp-annotated", "tptp-bare", "latex",
                              "prover9"),
    }


#: dialect -> the operator levels, tightest first: ``(operators of the level, what a chain
#: without brackets does)``. ``"left"`` / ``"right"``: a chain of ONE operator groups that way;
#: ``None``: it is a syntax error. Two DIFFERENT operators of one level are a syntax error next
#: to each other in every dialect. ``tests/test_syntax_spec.py`` parses every pair.
OPERATOR_LEVELS = {
    "unicode": ((("¬",), "right"), (("∧", "∨", "⊕"), "left"), (("→",), "right"),
                (("↔",), "right")),
    "latex": ((("\\lnot",), "right"), (("\\land", "\\lor", "\\oplus"), "left"),
              (("\\rightarrow",), "right"), (("\\leftrightarrow",), "right")),
    "tptp": ((("~",), "right"), (("&",), "left"), (("|",), "left"), (("=>",), "right"),
             (("<=>", "<~>"), None)),
    "prover9": ((("-",), "right"), (("&",), "left"), (("|",), "left"), (("->",), "right"),
                (("<->",), None)),
}


def _operators() -> dict:
    return {
        "summary": (
            "Precedence, loosest binding LAST. Unary negation binds tightest; "
            "the biconditional loosest. Implication is right-associative. The "
            "dialects differ in the middle and at the loose end: 'levels' "
            "lists them per dialect, and 'unicode_grammar_is_stricter' says "
            "what the kit's own syntax and LaTeX refuse where TPTP and "
            "Prover9 resolve."),
        "levels": {
            "note": "Per dialect, tightest level first. 'chain' is what "
                    "'x op y op z' with ONE operator does: 'left' reads "
                    "(x op y) op z, 'right' reads x op (y op z), null is a "
                    "syntax error. Two different operators of one level next "
                    "to each other are always a syntax error: bracket them.",
            **{dialect: [{"operators": list(operators), "chain": chain}
                         for operators, chain in levels]
               for dialect, levels in OPERATOR_LEVELS.items()},
        },
        "unicode_grammar_is_stricter": (
            "In the kit's OWN unicode syntax, and in LaTeX, ∧, ∨ and ⊕ sit at "
            "ONE level and may not be mixed without brackets: 'A ∧ B ∨ C' is a "
            "SYNTAX ERROR, not a formula with a default precedence. A chain of the same "
            "connective is fine ('A ∧ B ∧ C'), and the levels relative to → "
            "and ↔ do apply ('A ∧ B → C' parses as '(A ∧ B) → C'). In TPTP "
            "and Prover9 the same input resolves by precedence ('a & b | c' is "
            "'(a & b) | c'). Bracket explicitly and all agree."),
        "exclusive_or_in_tptp": (
            "TPTP puts <~> on the level of <=>, LOOSER than => and |, where the "
            "kit's ⊕ stands next to ∧ and ∨: 'a <~> b | c' is 'a <~> (b | c)' "
            "and 'p => q <~> r' is '(p => q) <~> r'. A chain of <~> or <=> "
            "needs brackets. Prover9 has no exclusive or."),
        "table": [
            {"operator": "negation", "unicode": "¬", "tptp": "~",
             "latex": "\\lnot", "prover9": "-", "binds": "tightest"},
            {"operator": "conjunction", "unicode": "∧", "tptp": "&",
             "latex": "\\land", "prover9": "&",
             "binds": "2 in TPTP and Prover9; one level with ∨/⊕ in unicode "
                      "and LaTeX"},
            {"operator": "disjunction", "unicode": "∨", "tptp": "|",
             "latex": "\\lor", "prover9": "|",
             "binds": "3 in TPTP and Prover9; one level with ∧/⊕ in unicode "
                      "and LaTeX"},
            {"operator": "exclusive or", "unicode": "⊕", "tptp": "<~>",
             "latex": "\\oplus", "prover9": None,
             "binds": "loosest in TPTP, one level with <=>; one level with "
                      "∧/∨ in unicode and LaTeX"},
            {"operator": "implication", "unicode": "→", "tptp": "=>",
             "latex": "\\rightarrow", "prover9": "->",
             "binds": "4, right-associative"},
            {"operator": "biconditional", "unicode": "↔", "tptp": "<=>",
             "latex": "\\leftrightarrow", "prover9": "<->", "binds": "loosest"},
        ],
        "bracketing_advice": (
            "'p <=> a & b' means 'p <=> (a & b)' — conjunction binds tighter "
            "than the biconditional, and this kit's parser reads it that way. "
            "Write the brackets anyway: some other TPTP tools reject the "
            "unbracketed form, and explicit brackets are never wrong."),
        "examples": _examples("tptp-biimplication-precedence"),
    }


def _quantifiers() -> dict:
    return {
        "summary": (
            "A quantifier binds ONE variable and scopes over the following "
            "prefix-level expression: an atom, a negation, another "
            "quantifier, or a PARENTHESISED formula. To scope over a "
            "connective, parenthesise it."),
        "forms": [
            {"meaning": "for all", "unicode": "∀x φ", "tptp": "![X]: φ",
             "latex": "\\forall x\\, φ", "prover9": "all X φ"},
            {"meaning": "there is", "unicode": "∃x φ", "tptp": "?[X]: φ",
             "latex": "\\exists x\\, φ", "prover9": "exists X φ"},
            {"meaning": "sorted (many-sorted mode only)",
             "unicode": "∀x:Person φ", "tptp": None, "latex": None,
             "prover9": None,
             "note": "Requires the msfol dialect; plain 'fol' rejects the "
                     "':Sort' annotation."},
        ],
        "scope_pitfall": (
            "'∀x P(x) → Q(x)' parses as '(∀x P(x)) → Q(x)' with a FREE x in "
            "Q(x). Write '∀x (P(x) → Q(x))'. A free variable is reported by "
            "the check tool — treat that report as a scoping bug, not a "
            "cosmetic warning."),
        "examples": _examples("universal", "existential", "sorted-quantifier"),
    }


def _counting() -> dict:
    return {
        "summary": (
            "The counting quantifier states a cardinality directly: '∃≥n x φ' "
            "is true iff at least n DISTINCT individuals satisfy φ ('∃≤n' at "
            "most, '∃=n' exactly). The bound stays symbolic, so a large n "
            "costs nothing to write down."),
        "forms": [
            {"meaning": "at least n", "unicode": "∃≥n x φ"},
            {"meaning": "at most n", "unicode": "∃≤n x φ"},
            {"meaning": "exactly n", "unicode": "∃=n x φ"},
        ],
        "why_not_an_existential_chain": (
            "Writing 'at least 40 carbons' as 40 nested existentials plus all "
            "pairwise inequalities means 780 inequality literals for n=40 — a "
            "documented cause of model-checking timeouts, and the model "
            "checker treats separately introduced variables as distinct "
            "anyway. '∃≥40 x Carbon(x)' is one node and is counted directly. "
            "Prefer the counting quantifier for every threshold statement."),
        "lowering": (
            "For backends without native counting the kit expands to the "
            "standard distinct-witnesses encoding automatically — you never "
            "need to write that expansion by hand."),
        "examples": _examples("counting", "counting-exact"),
    }


def _chemistry() -> dict:
    from ..chem import CHEMLOG_GROUPS

    vocabulary = {name: list(names) for name, names in CHEMLOG_GROUPS.items()}
    return {
        "summary": (
            "A molecule is a finite first-order structure: the non-hydrogen "
            "atoms are the domain, atom properties are unary predicates, "
            "bonds are binary predicates, and whole-molecule properties are "
            "0-ary. A class definition is a sentence checked against that "
            "structure."),
        "critical_dialect_note": (
            "This vocabulary uses LOWERCASE predicate names (c, o, n, s). In "
            "the kit's unicode syntax those are variables/functions, so "
            "chemical definitions MUST be written in TPTP, where lowercase is "
            "a predicate. Pin it with dialect='tptp_bare' rather than relying "
            "on detection."),
        "signature": {
            "atom_types": vocabulary["atom_types"],
            "any_atom": vocabulary["any_atom"],
            "hydrogen_count": vocabulary["hydrogen_count"],
            "charge": vocabulary["charge"],
            "chirality": vocabulary["chirality"],
            "bonds_binary": vocabulary["bonds"],
            "molecule_global_nullary": vocabulary["molecule_global"],
            "computed": vocabulary["computed"],
            "open_families": "has_<n>_hs, charge_p<n> and charge_m<n> exist for "
                             "every n a molecule needs (has_4_hs holds of the "
                             "carbon of methane); the lists show the usual ones.",
            "note": "Bond relations are stored SYMMETRICALLY (both "
                    "directions), so bSINGLE(a,b) implies bSINGLE(b,a) is "
                    "present as a separate pair — do not add symmetry axioms.",
        },
        "computed_predicates": (
            "Ring membership, aromaticity and connectivity are supplied as "
            "COMPUTED predicates on the structure, which decides them "
            "algorithmically, and may be used freely in a definition. "
            "in_ring_of_size_6(X) says that X belongs to a six-membered RING, "
            "one of the smallest rings of the molecule; it does not say that X "
            "lies on some cycle of six bonds, which in a bridged or fused "
            "system can run around two smaller rings. same_fragment(X,Y) and "
            "carbon_connected(X,Y) are connectedness over any path length, "
            "which no first-order formula over the bonds can state."),
        "class_definition_shape": (
            "A class is defined as a 0-ary predicate equivalence: "
            "'className <=> (superClass & ?[A1,A2]: (...))'. Do NOT give the "
            "defined predicate an argument — 'className(X) <=> ...' leaves X "
            "unbound on the right and is a documented failure mode."),
        "examples": _examples("tptp-lowercase-predicates", "tptp-quoted-name"),
    }


def _description_logic() -> dict:
    return {
        "summary": (
            "unicode_logic_kit.dl reasons over the description logic ALCHQ "
            "(ALC plus role hierarchies/transitive roles 'H'/'S' and "
            "qualified number restrictions 'Q'). Its MCP tools (dl_* in "
            "unicode_logic_kit.mcp.server) take CONCEPT text, never a full FOL "
            "formula — parsed by one of two wholly separate grammars, chosen "
            "by each tool's own `syntax` argument. This is a DIFFERENT input "
            "language from every other topic in this spec: api.parse_any "
            "cannot read either of them, and neither of them can read a FOL "
            "formula."),
        "syntaxes": [
            {"syntax": "alc", "default": True,
             "note": "The glyph syntax Concept.to_unicode() itself emits "
                     "(dl.parse_concept) — ⊤ ⊥ ¬ ⊓ ⊔ ∃ ∀ ≥ ≤, no ASCII "
                     "fallback for the operators (an ASCII 'A'/'E' keyword "
                     "would swallow real concept/role names, which commonly "
                     "look exactly like that)."},
            {"syntax": "manchester", "default": False,
             "note": "The W3C OWL 2 Manchester Syntax (dl.parse_manchester), "
                     "restricted to what ALCHQ can express — keyword-based "
                     "('and'/'or'/'not'/'some'/'only'/'min'/'max'/'exactly'), "
                     "the notation Protege and most OWL tooling show by "
                     "default."},
        ],
        "concept_constructors": [
            {"meaning": "top (everything)", "alc": "⊤", "manchester": "owl:Thing"},
            {"meaning": "bottom (nothing)", "alc": "⊥", "manchester": "owl:Nothing"},
            {"meaning": "concept name", "alc": "Person", "manchester": "Person"},
            {"meaning": "negation", "alc": "¬C", "manchester": "not C"},
            {"meaning": "intersection", "alc": "C ⊓ D", "manchester": "C and D"},
            {"meaning": "union", "alc": "C ⊔ D", "manchester": "C or D"},
            {"meaning": "existential restriction", "alc": "∃r.C",
             "manchester": "r some C"},
            {"meaning": "value restriction", "alc": "∀r.C", "manchester": "r only C"},
            {"meaning": "at-least number restriction", "alc": "≥n r.C",
             "manchester": "r min n C  (C optional, defaults to owl:Thing)"},
            {"meaning": "at-most number restriction", "alc": "≤n r.C",
             "manchester": "r max n C  (C optional, defaults to owl:Thing)"},
            {"meaning": "exact number restriction (desugars to ≥n ⊓ ≤n)",
             "alc": None, "manchester": "r exactly n C  (C optional)"},
        ],
        "precedence": (
            "⊔ loosest, then ⊓, then ¬/∃/∀/≥/≤ (all equal), then atoms/⊤/⊥ "
            "tightest — identical in both syntaxes (dl.parser and "
            "dl.owl_manchester share the same lattice, just spelling the "
            "operators as glyphs vs. keywords), so '∃r.C ⊓ D' and "
            "'r some C and D' both mean '(∃r.C) ⊓ D', and a filler beyond a "
            "bare name needs parentheses either way: '∃r.(C ⊓ D)' / "
            "'r some (C and D)'."),
        "rbox_axioms": [
            {"meaning": "role inclusion r ⊑ s", "alc": None,
             "manchester": "r SubPropertyOf s"},
            {"meaning": "transitivity declaration Trans(r)", "alc": None,
             "manchester": "r Characteristics: Transitive"},
        ],
        "tbox_gci_axioms": [
            {"meaning": "concept inclusion C ⊑ D", "alc": None,
             "manchester": "C SubClassOf D"},
            {"meaning": "concept equivalence C ≡ D", "alc": None,
             "manchester": "C EquivalentTo D"},
        ],
        "tool_json_shapes": {
            "summary": (
                "Every dl_* MCP tool takes concept/axiom TEXT under `syntax` "
                "(as above) plus, where a TBox/ABox is needed, plain JSON "
                "rows — never Python TBox/ABox objects directly."),
            "row_rules": (
                "One row states one axiom; a key beyond those of its form is "
                "refused, never dropped. A <role> is a role NAME, read as "
                "`syntax` reads the role of a restriction (an inverse role is "
                "refused); a <property>, a <datatype> and a <data range> are "
                "Manchester text in both syntaxes. The tableau refuses by name "
                "the rows it does not decide (the data rows among them)."),
            "tbox_rows": [
                {"shape": "{\"sub\": <text>, \"sup\": <text>}",
                 "meaning": "general concept inclusion sub ⊑ sup",
                 "example": {"sub": "A", "sup": "B"}},
                {"shape": "{\"equiv\": [<text>, <text>]}",
                 "meaning": "equivalence (added as the two inclusions)",
                 "example": {"equiv": ["A", "B"]}},
                {"shape": "{\"subrole\": <role>, \"suprole\": <role>}",
                 "meaning": "role inclusion subrole ⊑ suprole (RBox 'H')",
                 "example": {"subrole": "r", "suprole": "s"}},
                {"shape": "{\"chain\": [<role>, <role>, ...], \"suprole\": <role>}",
                 "meaning": "property chain r1 ∘ r2 ∘ ... ⊑ suprole",
                 "example": {"chain": ["r", "s"], "suprole": "t"}},
                {"shape": "{\"domainrole\": <role>, \"domain\": <text>}",
                 "meaning": "whatever has the role is in the concept",
                 "example": {"domainrole": "r", "domain": "A"}},
                {"shape": "{\"rangerole\": <role>, \"range\": <text>}",
                 "meaning": "whatever the role leads to is in the concept",
                 "example": {"rangerole": "r", "range": "A"}},
                *({"shape": f"{{\"{key}\": <role>}}", "meaning": meaning,
                   "example": {key: "r"}}
                  for key, meaning in (
                      ("transitive", "Trans(role) declaration (RBox 'S')"),
                      ("symmetric", "r(a, b) implies r(b, a)"),
                      ("asymmetric", "r(a, b) excludes r(b, a)"),
                      ("reflexive", "r(a, a) for every a"),
                      ("irreflexive", "r(a, a) for no a"),
                      ("functional", "at most one r-successor"),
                      ("inversefunctional", "at most one r-predecessor"))),
                {"shape": "{\"inverseroles\": [<role>, <role>]}",
                 "meaning": "p(a, b) iff q(b, a)",
                 "example": {"inverseroles": ["p", "q"]}},
                {"shape": "{\"disjointroles\": [<role>, <role>, ...]}",
                 "meaning": "no pair is in two of the roles",
                 "example": {"disjointroles": ["p", "q"]}},
                {"shape": "{\"equivroles\": [<role>, <role>, ...]}",
                 "meaning": "the roles have the same pairs",
                 "example": {"equivroles": ["p", "q"]}},
                {"shape": "{\"subdata\": <property>, \"supdata\": <property>}",
                 "meaning": "data property inclusion",
                 "example": {"subdata": "d", "supdata": "e"}},
                {"shape": "{\"domaindata\": <property>, \"domain\": <text>}",
                 "meaning": "whatever has the data property is in the concept",
                 "example": {"domaindata": "d", "domain": "A"}},
                {"shape": "{\"rangedata\": <property>, \"range\": <data range>}",
                 "meaning": "the values of the data property are in the range",
                 "example": {"rangedata": "d", "range": "xsd:integer"}},
                {"shape": "{\"datatype\": <datatype>, \"definition\": <data range>}",
                 "meaning": "datatype definition; the name is a datatype in "
                            "every other row",
                 "example": {"datatype": "Digit", "definition": "xsd:integer"}},
                {"shape": "{\"functionaldata\": <property>}",
                 "meaning": "at most one value of the data property",
                 "example": {"functionaldata": "d"}},
                {"shape": "{\"equivdata\": [<property>, <property>, ...]}",
                 "meaning": "the data properties have the same values",
                 "example": {"equivdata": ["d", "e"]}},
                {"shape": "{\"disjointdata\": [<property>, <property>, ...]}",
                 "meaning": "no value is shared by two of the data properties",
                 "example": {"disjointdata": ["d", "e"]}},
            ],
            "abox_shape": {
                "concepts": "[[individual, concept_text], ...] "
                            "(individual : concept)",
                "roles": "[[a, b, role], ...] ((a, b) : role)",
                "distinct": "[[a, b], ...] (a ≠ b — the ONLY thing that "
                            "forces two individuals apart; without a unique "
                            "name assumption, two names may otherwise denote "
                            "the same individual)",
                "same": "[[a, b], ...] (a = b)",
                "negative_roles": "[[a, b, role], ...] (not (a, b) : role)",
                "data": "[[individual, property, literal], ...] (the literal in "
                        "Manchester text: \"400\"^^xsd:integer, \"abc\"@en)",
                "negative_data": "[[individual, property, literal], ...] (the "
                                 "individual does not have that value)",
            },
        },
        "number_restrictions_need_simple_roles": (
            "A qualified number restriction (≥n r.C / ≤n r.C, or Manchester "
            "'min'/'max'/'exactly') may not target a role that is itself "
            "transitive, or has a transitive sub-role via the RBox — "
            "combining unrestricted transitivity with counting makes "
            "satisfiability undecidable. Naming such a role raises "
            "NonSimpleRoleError, a structured {\"error\": {...}} (not the "
            "ok=False text-parse shape — the CONCEPT text parsed fine; it is "
            "the REASONING step that refuses the combination)."),
        "class_definition_note": (
            "Unlike the 'chemistry' topic's FOL formulas, a DL concept has "
            "no free variable to accidentally leave open — 'Person and "
            "hasChild some Doctor' is already a closed description of a "
            "SET of individuals, so there is no 0-ary-predicate convention "
            "to remember here."),
        "examples": _dl_examples(
            "alc-and-exists", "alc-negated-conjunction",
            "manchester-and-some", "manchester-only",
            "manchester-number-restriction", "manchester-thing-nothing"),
    }


def _errors() -> dict:
    return {
        "summary": (
            "The failure modes observed in LLM-generated chemical FOL, with "
            "the fix for each. The first three are measured failure classes "
            "from a published evaluation, not hypotheticals."),
        "classes": [
            {"kind": "biimplication_bracketing",
             "symptom": "'predicate(x) <=> condition1 & condition2' rejected "
                        "by some TPTP parsers.",
             "fix": "Bracket the right-hand side: '<=> (condition1 & "
                    "condition2)'. This kit's parser accepts both and reads "
                    "them identically, and the repair tool can rewrite the "
                    "text for you.",
             "topic": "operators"},
            {"kind": "mixed_same_level_connectives",
             "symptom": "'A ∧ B ∨ C' rejected with \"Unexpected character "
                        "'∨' … Hint: Cannot mix …\". The message names the "
                        "token in front of the connective, so it can read "
                        "like a complaint about that name — it is not.",
             "fix": "Bracket the intended grouping: '(A ∧ B) ∨ C' or "
                    "'A ∧ (B ∨ C)'. The kit's unicode grammar puts ∧, ∨ and "
                    "⊕ on ONE level and refuses to guess between the two "
                    "readings; renaming anything will fail in the same place. "
                    "TPTP and Prover9 do apply a precedence, which is why the "
                    "same input is accepted there; LaTeX refuses it as well.",
             "topic": "operators"},
            {"kind": "invalid_predicate_name",
             "symptom": "A chemical name used as a predicate starts with a "
                        "digit or contains punctuation, e.g. '(2S)Flavan4One' "
                        "or '1,2-diacyl-sn-glycero-3-phosphocholine'.",
             "fix": "What single quotes can hold depends on what the name "
                    "is. A CONSTANT of any name is written in single quotes "
                    "in the kit's own unicode syntax and in TPTP alike "
                    "('1,2-diacyl', 'John Doe'). A PREDICATE or a FUNCTION "
                    "name has no quoted form in the unicode syntax, where "
                    "'Foo'(x) is a syntax error; write the formula in TPTP "
                    "(dialect='tptp_bare'), where any characters are allowed "
                    "inside a quoted atomic word, or let repair_formula "
                    "rename the predicate (the original is kept in its "
                    "'names'). Do NOT invent a sanitised camel-case name by "
                    "hand: that silently discards chemically meaningful "
                    "prefixes and breaks the link to the ontology class.",
             "topic": "naming"},
            {"kind": "unbound_variable",
             "symptom": "'threeOxoSteroid(X) <=> (steroid & ?[A1]: c(A1))' — "
                        "X appears on the left but is never bound on the "
                        "right.",
             "fix": "A class definition is 0-ary: drop the argument, "
                    "'threeOxoSteroid <=> (...)'. Never 'fix' it by adding a "
                    "quantifier without knowing what was meant — that changes "
                    "the claim.",
             "topic": "chemistry"},
            {"kind": "redundant_inequalities",
             "symptom": "Dozens of existential variables plus every pairwise "
                        "'!=' between them.",
             "fix": "Use the counting quantifier. Separately introduced "
                    "existential variables are already treated as distinct "
                    "under the all_different convention, so the inequalities "
                    "are pure cost.",
             "topic": "counting"},
            {"kind": "over_general_definition",
             "symptom": "The definition matches far more molecules than the "
                        "class has members (high recall, very low precision).",
             "fix": "Check whether a tiny structure already satisfies it — a "
                    "definition of a 50-atom class satisfied by a 3-atom "
                    "model is under-constrained. Add the constraints that "
                    "distinguish the class from its superclass, not just the "
                    "ones it shares with it.",
             "topic": "chemistry"},
        ],
    }


_TOPIC_BUILDERS = {
    "overview": _overview, "naming": _naming, "dialects": _dialects,
    "operators": _operators, "quantifiers": _quantifiers,
    "counting": _counting, "chemistry": _chemistry,
    "description-logic": _description_logic, "errors": _errors,
}


def syntax_spec(topic: str = "overview",
                dialect: Optional[str] = None) -> Dict:
    """Return the syntax specification for ``topic``.

    Topics: ``overview`` (dialects and the one mistake everyone makes),
    ``naming`` (what makes a symbol a variable, constant, predicate or
    function — and how TPTP inverts it), ``dialects``, ``operators``
    (precedence table), ``quantifiers`` (scope rules), ``counting`` (the
    cardinality quantifier and why it replaces existential chains),
    ``chemistry`` (molecule-as-structure signature), ``description-logic``
    (ALCHQ concept syntax — glyph or OWL Manchester — plus the TBox/ABox JSON
    row shapes the ``dl_*`` MCP tools expect), ``errors`` (measured LLM
    failure modes with fixes). ``dialect`` narrows the examples to one
    FOL-family dialect, or (``description-logic`` only) one DL ``syntax``
    (``"alc"``/``"manchester"``), where that makes sense.

    Raises:
        ValueError: unknown ``topic`` — the message lists the valid ones.
    """
    if topic not in _TOPIC_BUILDERS:
        raise ValueError(
            f"syntax_spec: unknown topic {topic!r} (one of "
            f"{list(SPEC_TOPICS)})")
    spec = dict(_TOPIC_BUILDERS[topic]())
    spec["topic"] = topic
    if dialect is not None and "examples" in spec:
        # description-logic's own EXAMPLES-alike (DL_EXAMPLES) keys its
        # per-example dialect as "syntax" (alc/manchester), never "dialect"
        # (see DL_EXAMPLES's own docstring for why it is a separate list) —
        # every other topic's examples use "dialect", so this falls back to
        # "syntax" only for that one topic rather than requiring every
        # example dict in the module to carry both keys.
        key = "dialect" if topic != "description-logic" else "syntax"
        spec["examples"] = [e for e in spec["examples"] if e[key] == dialect]
        spec["filtered_to_dialect"] = dialect
    return spec
