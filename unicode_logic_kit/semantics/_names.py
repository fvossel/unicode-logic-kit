"""The names one evaluation of a formula in a keyed model goes by.

A model whose valuation is a table of texts (a Kripke model, an intuitionistic or a graded one)
is read by TEXT twice: an atom is found under its key, and an individual of a domain is named in
that key by its own text. :class:`EvaluationNames` is the one place both happen, so that every
evaluator refuses two atoms with one key, before it evaluates anything, and puts the same term
for an individual in place of a quantified variable.
"""

from typing import Any, Dict, FrozenSet, Iterable, Set

from ..fol._atom_keys import AtomKeys
from ..fol._msfl_nodes import key_text
from ..fol._truth_constants import truth_value
from ..fol.nodes import (
    Atom, Cardinality, Constant, Count, Function, Node, Number, Quantifier, SortedCardinality,
    SortedCount, SortedQuantifier, Variable,
)
from ._modal_reject import holds_cardinality

#: The nodes that bind an object variable over their ``formula``.
_OBJECT_BINDERS = (Quantifier, SortedQuantifier, Count, SortedCount, Cardinality,
                   SortedCardinality)


def nullary_functions_as_constants(formula: Node) -> Node:
    """``formula`` with every function of no arguments written as the constant of its name.

    ``foo()`` and ``foo`` are one symbol (:func:`~unicode_logic_kit.fol._fol_nodes.constant_symbol_name`).
    A route that treats the two node classes differently in many places asks for this form once.
    """
    if not any(isinstance(node, Function) and not node.args for node in formula.walk()):
        return formula

    def rewrite(node: Node) -> Node:
        if isinstance(node, Function) and not node.args:
            return Constant(node.name)
        return node.map_children(rewrite)

    return rewrite(formula)


def individual_name(individual: Any) -> str:
    """The text that names ``individual`` in the keys of a valuation.

    An individual is any hashable value: a string is its own name, a number is named by its
    numeral (``P(7)`` is about the individual ``7``, and ``7.0`` is the same number), and any
    other value by ``str``.
    """
    if isinstance(individual, str):
        return individual
    if isinstance(individual, (int, float)) and not isinstance(individual, bool):
        return key_text(Number(individual))
    return str(individual)


def refuse_alike_individuals(domains: Iterable[Iterable[Any]], where: str) -> None:
    """Refuse two different individuals of one model with one name (``7`` and ``'7'``).

    Raises:
        ValueError: their atoms would share every entry of the valuation. ``where`` is the
            model class, which the message names.
    """
    individuals: Set[Any] = set()
    for domain in domains:
        individuals.update(domain)
    named: Dict[str, Any] = {}
    for individual in individuals:
        other = named.setdefault(individual_name(individual), individual)
        if other is not individual and other != individual:
            raise ValueError(
                f"{where}: the individuals {other!r} and {individual!r} are both named "
                f"{individual_name(individual)!r} in the keys of a valuation, so an atom about "
                "one would be read as an atom about the other. Rename one of them.")


class EvaluationNames(AtomKeys):
    """The atoms (by key) and the individuals (by term) of one evaluation of ``formula``.

    Every atom of ``formula`` that is looked up as it is written is recorded at once, so two
    atoms with one key are refused before anything is evaluated: a short-circuit would otherwise
    decide whether the pair is noticed. The instances of a quantifier are recorded when they are
    reached.
    """

    def __init__(self, route: str, formula: Node) -> None:
        super().__init__(route)
        written: Dict[Atom, None] = {}
        self._terms: Dict[str, Node] = {}
        self._read(formula, frozenset(), written)
        if len(written) > 1:                # one atom has no other to be compared with
            for atom in written:
                self.key(atom)

    def term_of(self, individual: Any) -> Node:
        """The term a quantifier puts in place of its variable for ``individual``.

        The name of the individual is all the model says about it, so where the formula has a
        numeral or a free variable of that name, that is the term (``P(7)`` is about the
        individual ``7`` or ``"7"`` of the domain, whichever it holds); any other individual is
        the constant of its name.
        """
        name = individual_name(individual)
        term = self._terms.get(name)
        return Constant(name) if term is None else term

    def _read(self, node: Node, bound: FrozenSet[str], written: Dict[Atom, None]) -> None:
        """Collect the atoms below ``node`` that hold no variable of ``bound``, and the numerals
        and free variables of all of them.

        An atom with a bound variable is not looked up as written: an individual is put in
        place of the variable first. (So ``∀x P(x) ∧ P('x')``, whose two atoms have one text,
        is no pair of atoms with one key.)
        """
        if isinstance(node, _OBJECT_BINDERS):
            self._read(node.formula, bound | {node.variable.name}, written)
            return
        if isinstance(node, Atom) and not holds_cardinality(node):
            if truth_value(node) is not None:
                return
            as_written = True
            for term in node.walk():
                if isinstance(term, Variable) and term.name in bound:
                    as_written = False
                elif isinstance(term, (Number, Variable)):
                    self._terms.setdefault(key_text(term), term)
            if as_written:
                written[node] = None
            return
        for child in node._child_nodes():
            self._read(child, bound, written)
