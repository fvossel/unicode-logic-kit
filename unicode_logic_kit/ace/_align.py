"""Align APE's reified TPTP vocabulary onto the mapping's — differential glue.

The ACE-2 correctness argument is a differential: for every corpus sentence
that BOTH routes cover, the kit-DRS route's FOL
(:func:`unicode_logic_kit.drt.export.drs_to_fol` over
:func:`unicode_logic_kit.ace.mapping.map_ace_drs`) must be Z3-equivalent to
Attempto's own reference translation (the TPTP output, read by
:func:`unicode_logic_kit.fol.tptp_input.parse_tptp`). The two sides speak
different dialects of the same signature — APE reifies what the mapping
names::

    Predicate2(e, see, s, o)        vs.   See(e, s, o)
    Property1(a, rich, pos)         vs.   Rich(a)
    Property2(a, tall, comp_than, m) vs.  Tall_comp_than(a, m)
    Relation(a, of, b)              vs.   Of(a, b)
    Modifier_adv(e, loudly, pos)    vs.   Loudly(e)
    Object(a, water, mass, na, na, na) vs. Water(a)
    'John', 30, string('Johnny')    vs.   john, c_30, c_Johnny

This module rewrites the APE side into the mapping side, atom by atom, with
the SAME name rules the mapping uses (imported from it, not re-implemented),
so the differential compares semantics rather than spelling. The rules look at
all symbols of a text at once (a word used as noun and as adjective is two
predicates), so the formula to align is the whole text's, ``conjoin``-ed first. It is private
test machinery in package form: the rewrite rules are themselves a claim
about the correspondence, and the differential is what checks that claim —
a wrong rule here makes sentences INequivalent and the test loud, never the
other way around. Anything outside the measured inventory raises.
"""

from __future__ import annotations

from typing import Dict, List, Optional

from ..fol._truth_constants import is_truth_constant
from ..fol.nodes import (
    And, Atom, Constant, Function, Implies, Node, Not, Number, Or, Quantifier,
    Variable,
)
from .mapping import (
    _named_constant, _number_constant, _predicate_names, _string_constant, _Symbol,
)

__all__ = ["align_ape_tptp_formula", "conjoin"]


def conjoin(formulas: List[Node]) -> Node:
    """One formula per sentence → one formula per text (∧-fold)."""
    if not formulas:
        raise ValueError("conjoin: no formulas")
    result = formulas[0]
    for f in formulas[1:]:
        result = And(result, f)
    return result


def align_ape_tptp_formula(formula: Node) -> Node:
    """Rewrite the parsed APE-TPTP formula of a whole text into the mapping vocabulary."""
    symbols = (_symbol_of_atom(n) for n in formula.walk() if isinstance(n, Atom))
    return _align(formula, _predicate_names({s for s in symbols if s is not None}))


def _align(node: Node, names: Dict[_Symbol, str]) -> Node:
    if isinstance(node, Quantifier):
        return Quantifier(node.type, node.variable, _align(node.formula, names))
    if isinstance(node, (And, Or, Implies)):
        return type(node)(_align(node.left, names), _align(node.right, names))
    if isinstance(node, Not):
        return Not(_align(node.formula, names))
    if isinstance(node, Atom):
        return _align_atom(node, names)
    raise NotImplementedError(
        f"APE TPTP alignment: {type(node).__name__} is not in the measured "
        "inventory of APE outputs")


def _atom_name(term: Node, what: str) -> str:
    if isinstance(term, Constant):
        return term.name
    raise NotImplementedError(
        f"APE TPTP alignment: expected a constant {what}, got "
        f"{type(term).__name__}")


#: APE's reified predicates: the part of speech of the word at position 1, and the position of
#: the degree. The remaining arguments are the kit atom's.
_REIFIED = {
    "Predicate1": ("verb", None), "Predicate2": ("verb", None), "Predicate3": ("verb", None),
    "Property1": ("adjective", 2), "Property2": ("adjective", 2),
    "Relation": ("relation", None), "Modifier_adv": ("adverb", 2),
    "Modifier_pp": ("preposition", None),
}


def _symbol_of_atom(atom: Atom) -> Optional[_Symbol]:
    """The word of ``atom`` as the mapping counts symbols, or None for an equality or ``$true``."""
    p, args = atom.predicate, atom.args
    if p in _REIFIED and len(args) >= 3:
        part, degree_at = _REIFIED[p]
        word = _atom_name(args[1], part)
        if part == "relation" and word != "of":
            raise NotImplementedError(
                f"APE TPTP alignment: relation kind {word!r} not measured")
        return part, word, "pos" if degree_at is None else _atom_name(args[degree_at], "degree")
    if p == "Object" and len(args) == 6:
        return "noun", _atom_name(args[1], "noun"), "pos"
    if p == "=" or is_truth_constant(atom):
        return None
    # a prettified unary noun (Man, Dog)
    return "noun", p[0].lower() + p[1:], "pos"


def _align_atom(atom: Atom, names: Dict[_Symbol, str]) -> Atom:
    symbol, args = _symbol_of_atom(atom), atom.args
    if atom.predicate in _REIFIED and len(args) >= 3:
        degree_at = _REIFIED[atom.predicate][1]
        args = tuple(a for i, a in enumerate(args) if i not in (1, degree_at))
    elif atom.predicate == "Object" and len(args) == 6:
        args = args[:1]
    return Atom(atom.predicate if symbol is None else names[symbol],
                tuple(_align_term(a) for a in args))


def _align_term(term: Node) -> Node:
    if isinstance(term, Variable):
        return term
    if isinstance(term, Constant):
        return Constant(_named_constant(term.name))
    if isinstance(term, Number):
        return Constant(_number_constant(term.value))
    if isinstance(term, Function) and term.name == "string" and len(term.args) == 1:
        inner = term.args[0]
        if isinstance(inner, Constant):
            return Constant(_string_constant(inner.name))
    raise NotImplementedError(
        f"APE TPTP alignment: term {type(term).__name__} is not in the "
        "measured inventory")
