"""Rewrite AST symbol names to MSFLParser-legal tokens for a round-trippable render.

An imported formula (e.g. from a TPTP file produced by an OWL→FOL translation) can
carry symbol names that the toolkit's AST accepts but the ``MSFLParser`` *lexer* does
not — IRIs with underscores and mixed case (``'http___example_org_Thing'`` →
``Http___example_org_Thing``), a predicate that starts lower-case, a variable with an
underscore, and so on. Rendering such a node with :meth:`Node.to_unicode_str` then
produces a string that does **not** re-parse. A CONSTANT is the exception: the Unicode
syntax writes a constant of any name in single quotes when its bare word would read as
something else (``'x1'``, ``'Alice'``, ``'G-910'``), so the text of a constant keeps the
name as it is, and a quoted constant is the way to keep a name in the Unicode syntax.

:func:`sanitize_names` is the other way, and it still renames: it gives every symbol
name a token that re-parses to its intended class, so
``parse(sanitized.to_unicode_str()) == sanitized``, and the names are bare words of
the plain shapes the ASCII targets take, with a mapping back to the originals:

- **predicates** → ``[A-Z][a-zA-Z0-9]*`` (uppercase-initial, alphanumeric). A sort is the
  unary predicate of its name, so it is renamed as that predicate;
- **functions** → a lowercase-initial alphanumeric name (``f``, ``fatherOf``);
- **constants** → kept if already a legal bare ``NAME`` or a ``c_…`` constant, else the explicit
  ``c_…`` constant form (so a single-letter or digit-bearing constant such as ``a`` /
  ``x1`` is a bare word that is no variable). A sorted constant is the constant of its name;
- **variables** → kept if already ``[a-z][0-9]*``, else mapped to ``v0`` / ``v1`` / …;
- **lambda parameters** and **nominals** → kept if a bare word the parser reads in their
  place, else ``v0`` / … and ``c_…``.

Every place that holds the name of a symbol is rewritten, with the same token: the bound name of a
quantifier over predicates, a predicate in argument position, the sort of a binder or a constant,
the slash set of an IF-logic quantifier, an agent. What the logic itself means by a name is no
symbol of the formula's and stays: the comparisons and the arithmetic operators, and the truth
constants ``$true`` and ``$false``.

Already-legal names pass through unchanged, so a clean classical formula is untouched: every legal
name claims its own token before an illegal one is given a replacement. Distinct original names of
one kind always map to distinct legal names (a replacement that would meet a name in use gets a
numeric suffix), so the rewrite is structure-preserving and the returned :class:`NameMapping`
recovers the originals. Pass the mapping back across calls to keep names consistent over
a whole problem (the same IRI maps to the same token in every formula); a legal name that a LATER
call brings, and whose token an earlier call gave to an illegal name, is the one legal name that is
renamed. :func:`sanitize_all` sees all formulas at once and has no such case.

Public API: :func:`sanitize_names`, :func:`sanitize_all`, :class:`NameMapping`.
"""

import re
from dataclasses import dataclass, field, replace
from typing import Callable, Dict, Iterator, List, Optional, Sequence, Set, Tuple

from ._identifiers import is_bare_constant, is_variable_name
from ._truth_constants import is_truth_constant
from .nodes import Atom, Function, Node

# Operator-valued predicate / function names are rendered as glyphs, not emitted as
# identifiers, so they are never renamed.
_COMPARISONS = frozenset({"=", "≠", "<", ">", "≤", "≥"})
_ARITH = frozenset({"+", "-", "*", "/"})

# The tokens a name of each class may keep. The alphabet is [A-Za-z0-9] throughout (and the
# underscore of the ``c_`` form): a digit is an ASCII digit, which ``str.isdigit`` does not ask
# for (it is true of ``²`` and ``٣`` too).
_CONSTANT_RE = re.compile(r"[a-z][a-zA-Z0-9]*[a-zA-Z][a-zA-Z0-9]*|c_[a-zA-Z0-9]+")
_FUNCTION_RE = re.compile(r"[a-z][a-zA-Z0-9]*")
_VAR_RE = re.compile(r"[a-z][0-9]*")
_PRED_RE = re.compile(r"[A-Z][a-zA-Z0-9]*")
_NO_TOKEN_CHARACTER = re.compile(r"[^a-zA-Z0-9]")

#: Class of :class:`NameMapping` -> whether a name of that class is legal as it is.
_LEGAL: Dict[str, Callable[[str], bool]] = {
    "predicate": lambda name: _PRED_RE.fullmatch(name) is not None,
    "function": lambda name: _FUNCTION_RE.fullmatch(name) is not None,
    "constant": lambda name: _CONSTANT_RE.fullmatch(name) is not None,
    "variable": lambda name: _VAR_RE.fullmatch(name) is not None,
    "parameter": lambda name: (is_variable_name(name) or is_bare_constant(name)
                               or _PRED_RE.fullmatch(name) is not None),
    "nominal": lambda name: is_variable_name(name) or _CONSTANT_RE.fullmatch(name) is not None,
}


def _alnum(name: str) -> str:
    """Keep only the ASCII-alphanumeric characters of ``name``."""
    return _NO_TOKEN_CHARACTER.sub("", name)


@dataclass
class NameMapping:
    """The original→legal renamings chosen by :func:`sanitize_names`, per symbol class.

    Each of ``predicate`` / ``function`` / ``constant`` / ``variable`` / ``parameter`` /
    ``nominal`` maps an original name to the legal token it was rewritten to (a legal name to
    itself). ``used`` is the set of tokens in use: no replacement for an illegal name is ever one
    of them, whatever its class. Two LEGAL names of different classes may be one word, as they are
    in the formula (a constant ``foo`` next to a function ``foo(…)``). Reuse one instance across
    calls to keep names consistent over a whole problem.
    """

    predicate: Dict[str, str] = field(default_factory=dict)
    function: Dict[str, str] = field(default_factory=dict)
    constant: Dict[str, str] = field(default_factory=dict)
    variable: Dict[str, str] = field(default_factory=dict)
    used: Set[str] = field(default_factory=set)
    _var_counter: int = 0
    parameter: Dict[str, str] = field(default_factory=dict)
    nominal: Dict[str, str] = field(default_factory=dict)
    #: The tokens that were made for an illegal name, which no later name may keep as its own.
    _replacements: Set[str] = field(default_factory=set)

    def reverse(self) -> Dict[str, str]:
        """Return a flat ``legal → original`` dict over every class (for recovery)."""
        out: Dict[str, str] = {}
        for table in (self.predicate, self.function, self.constant, self.variable,
                      self.parameter, self.nominal):
            for orig, legal in table.items():
                out[legal] = orig
        return out

    # -- internal --------------------------------------------------------------
    def _reserve(self, candidate: str) -> str:
        """Return ``candidate`` (or ``candidate``+suffix) not yet used; reserve it."""
        chosen = candidate
        i = 2
        while chosen in self.used:
            chosen = f"{candidate}{i}"
            i += 1
        self.used.add(chosen)
        return chosen

    def _token(self, kind: str, name: str, make: Callable[[str], str]) -> str:
        """The token of ``name`` in the class ``kind`` (memoised).

        A legal name is its own token, unless that token already stands for an illegal name; an
        illegal one gets what ``make`` builds, moved off every token in use.
        """
        table: Dict[str, str] = getattr(self, kind)
        if name not in table:
            if _LEGAL[kind](name) and name not in self._replacements:
                self.used.add(name)
                table[name] = name
            else:
                table[name] = self._reserve(make(name))
                self._replacements.add(table[name])
        return table[name]

    def _fresh_variable(self, _name: str) -> str:
        """The next of ``v0``, ``v1``, … that is not in use."""
        while True:
            candidate = f"v{self._var_counter}"
            self._var_counter += 1
            if candidate not in self.used:
                return candidate

    def for_predicate(self, name: str) -> str:
        """Legal predicate token for ``name`` (memoised)."""
        def make(name: str) -> str:
            base = _alnum(name)
            if not base[:1].isalpha():
                base = "P" + base
            return base[0].upper() + base[1:]
        return self._token("predicate", name, make)

    def for_function(self, name: str) -> str:
        """Legal function token (a lowercase-initial name) for ``name`` (memoised)."""
        def make(name: str) -> str:
            base = _alnum(name)
            if not base[:1].isalpha():
                base = "f" + base
            base = base[0].lower() + base[1:]
            if sum(ch.isalpha() for ch in base) < 2:   # a NAME, so that it is not spelled like a variable
                base = base + "fn"
            return base
        return self._token("function", name, make)

    def for_constant(self, name: str) -> str:
        """Legal constant token for ``name``: a legal bare NAME or ``c_`` constant kept as it is,
        otherwise the ``c_`` form (memoised)."""
        return self._token("constant", name, lambda name: "c_" + (_alnum(name) or "0"))

    def for_variable(self, name: str) -> str:
        """Legal variable token for ``name``: keep ``[a-z][0-9]*``, else map to v0/v1/… (memoised)."""
        return self._token("variable", name, self._fresh_variable)

    def for_parameter(self, name: str) -> str:
        """Legal token for the lambda parameter ``name``: a variable, a name or a predicate symbol
        kept as it is, else v0/v1/… (memoised)."""
        return self._token("parameter", name, self._fresh_variable)

    def for_nominal(self, name: str) -> str:
        """Legal token for the nominal ``name``: a bare word kept as it is, else the ``c_`` form
        (memoised)."""
        return self._token("nominal", name, lambda name: "c_" + (_alnum(name) or "w"))


#: Kind of name (``Node._NAMES`` / ``Node._BINDS``) -> the class of :class:`NameMapping` it is in.
_CLASS_OF_KIND = {"individual": "variable", "predicate": "predicate", "function": "function",
                  "constant": "constant", "lambda": "parameter", "nominal": "nominal"}


def _is_logical(node: Node) -> bool:
    """Whether the name ``node`` carries belongs to the logic and not to the formula."""
    if isinstance(node, Atom):
        return node.predicate in _COMPARISONS or is_truth_constant(node)
    return isinstance(node, Function) and node.name in _ARITH


def _names_held(node: Node) -> Iterator[Tuple[str, str, object]]:
    """``(class, field, value)`` for every field of ``node`` itself that holds the name of a symbol.

    The value is the name, or a tuple of names (a slash set). A bound variable, parameter or nominal
    is a child node and answers for itself; a bound predicate is a plain string of its quantifier.
    """
    if node._NAMES is not None and not _is_logical(node):
        kind, name_field = node._NAMES
        yield _CLASS_OF_KIND[kind], name_field, getattr(node, name_field)
    if node._BINDS is not None and isinstance(getattr(node, node._BINDS[1]), str):
        yield _CLASS_OF_KIND[node._BINDS[0]], node._BINDS[1], getattr(node, node._BINDS[1])
    if isinstance(getattr(node, "sort", None), str):
        yield "predicate", "sort", getattr(node, "sort")
    if getattr(node, "slashed", None):
        yield "variable", "slashed", getattr(node, "slashed")


def _rewrite(node: Node, m: NameMapping) -> Node:
    """Rebuild ``node`` with every symbol name replaced via ``m``.

    A name is renamed uniformly within its class, so a binder's bound name and its occurrences get
    the same legal name — binding structure is preserved without per-binder special-casing.
    """
    changes = {}
    for table, name_field, value in _names_held(node):
        token = getattr(m, f"for_{table}")
        changes[name_field] = tuple(map(token, value)) if isinstance(value, tuple) else token(value)
    if changes:
        node = replace(node, **changes)
    return node.map_children(lambda c: _rewrite(c, m))


def _register(nodes: Sequence[Node], m: NameMapping) -> None:
    """Give every symbol of ``nodes`` its token: first the legal names, then the others, each in
    first-occurrence order (deterministic)."""
    held = [(table, name) for node in nodes for inner in node.walk()
            for table, _, value in _names_held(inner)
            for name in (value if isinstance(value, tuple) else (value,))]
    # ``sorted`` is stable, so each of the two groups keeps the order of occurrence
    for table, name in sorted(dict.fromkeys(held), key=lambda symbol: not _LEGAL[symbol[0]](symbol[1])):
        getattr(m, f"for_{table}")(name)


def sanitize_names(node: Node, mapping: Optional[NameMapping] = None) -> Tuple[Node, NameMapping]:
    """Return ``(sanitized_node, mapping)`` with all names rewritten to legal tokens.

    ``parse(sanitized_node.to_unicode_str()) == sanitized_node`` holds for the default
    ``MSFLParser`` (FOL mode), and in the mode of the formula for a sorted, modal or higher-order
    one. Already-legal names are unchanged, and so are the truth constants. Pass the returned
    ``mapping`` back in (``mapping=…``) to keep names consistent across formulas of one
    problem; use :meth:`NameMapping.reverse` to recover the originals.

    Args:
        node: any AST node (typically a classical FOL formula from an importer).
        mapping: an existing :class:`NameMapping` to extend, or ``None`` for a fresh one.

    Returns:
        The rewritten node and the (possibly extended) mapping.
    """
    sanitized, mapping = sanitize_all([node], mapping)
    return sanitized[0], mapping


def sanitize_all(nodes, mapping: Optional[NameMapping] = None) -> Tuple[List[Node], NameMapping]:
    """Sanitize a sequence of formulas with one shared, consistent :class:`NameMapping`.

    Returns ``(sanitized_nodes, mapping)``; the same original symbol maps to the same
    legal token in every formula, so a whole TPTP/Prover9 problem stays coherent, and a legal name
    of any formula keeps its token.
    """
    if mapping is None:
        mapping = NameMapping()
    nodes = list(nodes)
    _register(nodes, mapping)
    return [_rewrite(n, mapping) for n in nodes], mapping
