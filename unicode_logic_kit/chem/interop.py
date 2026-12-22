"""ChemLog TPTP ↔ kit AST — the name bridge between the two halves.

ChemLog's axioms and the FOL definitions LLMs generate for chemical classes
are written in TPTP, where a predicate is LOWERCASE (``c(Ac)``, ``bDOUBLE``)
and a variable is UPPERCASE. The kit's own convention is the exact inverse,
so :func:`unicode_logic_kit.fol.tptp_input.parse_tptp_formula` capitalises
every predicate on import: ``c/1`` arrives as ``C/1``, ``bSINGLE/2`` as
``BSINGLE/2``.

That is correct and injective, but it means a formula imported from TPTP
does NOT line up with the structure :func:`unicode_logic_kit.chem.mol_to_structure`
builds, which carries ChemLog's own lowercase spelling — evaluation then
fails loudly with an uninterpreted symbol rather than silently, which is
right, but useless. This module closes the gap explicitly: it renames the
chemical vocabulary back to its ChemLog spelling after import, and forward
again before export.

**The renaming is checked for injectivity, not assumed.** Two distinct
ChemLog names that capitalise to the same kit name would silently merge two
predicates into one — the classic non-injective-lowercasing soundness bug
this kit has been bitten by before (see ``atp/tptp_ncl``'s collision check).
:data:`KIT_TO_CHEMLOG` is therefore built once at import time and the
construction raises if the mapping is not a bijection on the known
vocabulary.

**The vocabulary has two open families.** A structure interprets the
hydrogen-count and charge predicate each of its atoms needs, ``has_4_hs`` for
the carbon of methane, ``charge_m2`` for a doubly charged anion, beyond the
canonical ones the tables list. :func:`to_chemlog_names` therefore asks the
naming functions about a name that is in no table, so that a formula can name
every predicate a structure can have.

**Only free symbols are renamed.** ``∃C (∃x C(x) ∧ ∃x ¬C(x))`` speaks about
some property ``C``, not about carbon: a predicate that a quantifier binds
keeps its name, and a binder whose name a renamed free symbol would run into is
itself renamed.

Symbols OUTSIDE the chemical vocabulary — the class predicates themselves
(``amideBond``, ``carboxylicAcid``) and any auxiliary predicate a generator
invents — are deliberately left in the kit's capitalised form. They have no
ChemLog spelling to restore, the capitalisation is injective on them too,
and inventing a round-trip for them would be guessing at a convention the
source never stated.
"""

from typing import Callable, Dict, FrozenSet, Tuple

from ..fol._identifiers import fresh_like, symbol_names
from ..fol.nodes import Node
from ..fol.spans import SpanMap, project_spans
from ..fol.tptp_input import parse_tptp_formula
from ._naming import CHEMLOG, open_family_alias
from .signature import CHEMLOG_SIGNATURE

__all__ = [
    "CHEMLOG_TO_KIT", "KIT_TO_CHEMLOG",
    "parse_chemlog_tptp", "to_kit_names", "to_chemlog_names",
    "rename_with_spans", "to_chemlog_names_with_spans",
]


def _kit_spelling(name: str) -> str:
    """How :func:`parse_tptp_formula` will render the TPTP name ``name``.

    The importer upper-cases the first character and leaves the rest alone;
    this mirrors that rule rather than importing the parser's private helper,
    so a change there surfaces as a failing round-trip test instead of a
    silent divergence.
    """
    return name[:1].upper() + name[1:] if name else name


def _build_maps() -> Tuple[Dict[str, str], Dict[str, str]]:
    """The chemical vocabulary's forward and inverse name maps.

    What the injectivity check below protects against, precisely: it checks
    injectivity under :func:`_kit_spelling` — capitalise the FIRST character
    only, leave the rest exactly as-is — because that is the ONE
    transformation this module's own round trip ever applies: the TPTP
    importer (:func:`~unicode_logic_kit.fol.tptp_input.parse_tptp_formula`)
    capitalises a parsed predicate's first character on the way IN, and
    :data:`KIT_TO_CHEMLOG`/:func:`to_chemlog_names` invert exactly that on
    the way back out. Two ChemLog names that differ only in the case of their
    FIRST character (``atom`` and ``Atom`` both become ``Atom``; there is no such
    pair among the 40 predicates of the current vocabulary, which has no
    function or constant symbols, but nothing stops a future addition from
    introducing one) would collide under this fold and are refused here
    rather than silently merged. Names that differ in the case of a later
    character stay two kit names (``isA`` and ``isa``).

    This check does NOT protect against a DIFFERENT, unrelated collision:
    a renderer that folds a kit-capitalised name back to TPTP text by
    lowercasing the WHOLE string rather than just its first character (see
    :func:`to_kit_names`'s own docstring) can make two DISTINCT
    kit-spelled names collapse to the SAME TPTP text on export — that is a
    problem for whatever renders TPTP text to catch (a case-preserving
    renderer, or a dedicated export-time collision guard), not something
    this module's own import-direction check can see, since this module
    only ever renames an already-parsed AST and never itself serialises one
    to TPTP text.

    Raises:
        ValueError: two ChemLog names share a kit spelling — the mapping
            would not be invertible and evaluation could silently conflate
            two predicates.
    """
    forward: Dict[str, str] = {}
    inverse: Dict[str, str] = {}
    names = (list(CHEMLOG_SIGNATURE.predicates)
             + list(CHEMLOG_SIGNATURE.functions)
             + sorted(CHEMLOG_SIGNATURE.constants))
    for name in names:
        kit = _kit_spelling(name)
        if kit in inverse and inverse[kit] != name:
            raise ValueError(
                "chem.interop: the chemical vocabulary is not injective under "
                f"the TPTP importer's capitalisation — {name!r} and "
                f"{inverse[kit]!r} both become {kit!r}; a formula using them "
                "could not be mapped back unambiguously")
        forward[name] = kit
        inverse[kit] = name
    return forward, inverse


_CHEMLOG_TO_KIT, _KIT_TO_CHEMLOG = _build_maps()

# Bound one at a time rather than by tuple unpacking: a `#:` comment cannot
# attach to an unpacking target, so both names would reach the API reference
# undocumented — and autodoc would fall back to describing `dict` itself.

#: ChemLog spelling -> the spelling the kit's TPTP importer produces
#: (``"bSINGLE"`` -> ``"BSINGLE"``, ``"c"`` -> ``"C"``): the importer
#: capitalises every predicate, and only these symbols are renamed back.
CHEMLOG_TO_KIT: Dict[str, str] = _CHEMLOG_TO_KIT

#: The inverse of :data:`CHEMLOG_TO_KIT`.
KIT_TO_CHEMLOG: Dict[str, str] = _KIT_TO_CHEMLOG


def _chemlog_name(kit_name: str) -> str:
    """The ChemLog spelling of a predicate the importer capitalised, ``kit_name`` itself for a
    predicate outside the chemical vocabulary."""
    if kit_name in KIT_TO_CHEMLOG:
        return KIT_TO_CHEMLOG[kit_name]
    lowered = kit_name[:1].lower() + kit_name[1:]
    return open_family_alias(lowered, CHEMLOG, CHEMLOG) or kit_name


def _kit_name(chemlog_name: str) -> str:
    """The inverse of :func:`_chemlog_name`."""
    if chemlog_name in CHEMLOG_TO_KIT:
        return CHEMLOG_TO_KIT[chemlog_name]
    return (_kit_spelling(chemlog_name) if open_family_alias(chemlog_name, CHEMLOG, CHEMLOG)
            else chemlog_name)


def _name_map(formula: Node, rename: Callable[[str], str]) -> Dict[str, str]:
    """``rename`` as a map over the symbols of ``formula``, without the names it keeps."""
    return {name: rename(name) for name in symbol_names(formula) if rename(name) != name}


def _free_predicates(node: Node, bound: FrozenSet[str] = frozenset()) -> FrozenSet[str]:
    """The predicates of ``node``, applied or in argument position, that no binder in it (and
    none of ``bound``) binds."""
    from ..fol.nodes import Atom, PredicateTerm, SecondOrderQuantifier

    if isinstance(node, SecondOrderQuantifier):
        return _free_predicates(node.formula, bound | {node.predicate})
    own = (node.predicate if isinstance(node, Atom)
           else node.name if isinstance(node, PredicateTerm) else None)
    found = frozenset() if own is None or own in bound else frozenset({own})
    return found.union(*(_free_predicates(child, bound) for child in node._child_nodes()))


def _rename(node: Node, mapping: Dict[str, str]) -> Node:
    """Rename the free predicate/function symbols of ``node`` by ``mapping``.

    Symbols absent from ``mapping`` are left untouched — that is what keeps
    class and auxiliary predicates alone (see the module docstring), and so is
    a predicate where a predicate quantifier binds it: it is the variable of
    that quantifier and no symbol of the vocabulary. A quantifier that binds a
    name some free symbol of its scope is renamed TO (``∃C`` over the carbon
    predicate ``c``, which becomes ``C``) would capture it, so the quantifier
    and what it binds take a fresh name. The shape of the tree never changes.
    """
    from ..fol.nodes import Atom, Function, PredicateTerm, SecondOrderQuantifier
    from dataclasses import replace as _replace

    taken = set(symbol_names(node)) | set(mapping.values())

    def walk(current: Node, bound: Dict[str, str]) -> Node:
        def predicate(name: str) -> str:
            return bound[name] if name in bound else mapping.get(name, name)

        if isinstance(current, SecondOrderQuantifier):
            name = current.predicate
            free = _free_predicates(current)
            if name in {predicate(symbol) for symbol in free}:
                name = fresh_like(name, avoid=taken)
                taken.add(name)
            return _replace(current, predicate=name, formula=walk(
                current.formula, {**bound, current.predicate: name}))
        if isinstance(current, Atom):
            return _replace(current,
                            predicate=predicate(current.predicate),
                            args=tuple(walk(a, bound) for a in current.args))
        if isinstance(current, PredicateTerm):
            return _replace(current, name=predicate(current.name))
        if isinstance(current, Function):
            renamed = mapping.get(current.name, current.name)
            return _replace(current, name=renamed,
                            args=tuple(walk(a, bound) for a in current.args))
        return current.map_children(lambda child: walk(child, bound))

    return walk(node, {})


def rename_with_spans(node: Node, mapping: Dict[str, str],
                      spans: SpanMap) -> Tuple[Node, SpanMap]:
    """:func:`_rename`, plus propagation of ``spans`` across the rewrite.

    The rename walk (see :func:`_rename`) only ever changes the name string of
    a predicate, a function or a predicate quantifier — never the
    number, order, or TYPE of a node's children — so it is a
    shape-preserving rewrite: :func:`unicode_logic_kit.fol.spans.project_spans`
    carries ``spans`` (PATH-keyed — see that module's docstring for why a
    path, not a node identity, is what stays meaningful across a rewrite that
    reconstructs every node on the path to a renamed leaf) onto
    ``renamed_node`` unchanged, since every path in ``spans`` still denotes
    the exact same structural position in ``renamed_node`` that it did in
    ``node``.

    Returns:
        ``(renamed_node, new_spans)`` — ``renamed_node`` is identical to
        ``_rename(node, mapping)``; ``new_spans`` is a
        :class:`~unicode_logic_kit.fol.spans.SpanMap` with the same path data,
        already bound (via :meth:`~unicode_logic_kit.fol.spans.SpanMap.rebind`)
        to ``renamed_node`` so ``new_spans.for_node(...)`` works against it.
    """
    renamed = _rename(node, mapping)
    return renamed, project_spans(node, renamed, spans)


def to_chemlog_names(formula: Node) -> Node:
    """Rename a kit-side formula's chemical symbols to ChemLog spelling.

    Apply to anything that came through the TPTP importer before evaluating
    it against a :func:`~unicode_logic_kit.chem.mol_to_structure` structure.
    """
    return _rename(formula, _name_map(formula, _chemlog_name))


def to_chemlog_names_with_spans(formula: Node, spans: SpanMap) -> Tuple[Node, SpanMap]:
    """:func:`to_chemlog_names`, plus propagation of ``spans`` — see
    :func:`rename_with_spans`."""
    return rename_with_spans(formula, _name_map(formula, _chemlog_name), spans)


def to_kit_names(formula: Node) -> Node:
    """The inverse of :func:`to_chemlog_names` — ChemLog spelling to kit spelling.

    Apply before handing a structure-side formula to a route that expects the
    kit's own capitalised naming convention. The unicode renderer
    (:meth:`~unicode_logic_kit.fol.nodes.Node.to_unicode_str`) is always a safe
    destination — it renders the name on the node as it is: a predicate or
    function by its own name, and a constant by its own name too, in single quotes
    when the bare word would not read back as that constant (``'1,2-diacyl'``).

    A route that re-renders the result to TPTP TEXT (e.g. for a prover
    backend) is a DIFFERENT case and is safe only if that renderer restores
    a mixed-case ChemLog name exactly, by folding just the first character
    back to lower case the way :func:`_kit_spelling` folded it up — not by
    lowercasing the name's ENTIRE string, which corrupts a ChemLog name that
    has further uppercase letters after the first one (``bSINGLE`` would
    come back as ``bsingle``, a different, uninterpreted symbol). Whether a
    given TPTP renderer does this correctly is that renderer's own
    contract, not something this function can guarantee on its caller's
    behalf — check it explicitly before trusting a
    ``to_kit_names`` → (render to TPTP) round trip for chemical vocabulary,
    the same way :func:`unicode_logic_kit.mcp.chem_tools.simplify_definition`
    does by using a case-preserving renderer rather than assuming any
    TPTP-rendering route is automatically safe.
    """
    return _rename(formula, _name_map(formula, _kit_name))


def parse_chemlog_tptp(text: str, *, repair: bool = True) -> Node:
    """Parse ChemLog-style TPTP into an AST that matches molecule structures.

    Parses ``text`` as a bare TPTP formula and renames the chemical
    vocabulary back to its ChemLog spelling, so the result can be evaluated
    directly against :func:`unicode_logic_kit.chem.mol_to_structure` output.

    ``repair=True`` (the default) first runs
    :func:`unicode_logic_kit.fol.repair_tptp_formula`, which absorbs the
    documented syntax failure modes of LLM-generated chemical FOL —
    unbracketed biconditionals and predicate names that need quoting — so a
    formula that a stricter parser would have rejected outright still
    arrives. Free variables are REPORTED by that layer, never silently
    bound: a definition written as ``className(X) <=> …`` is a semantic
    error only its author can resolve.

    Raises:
        ValueError: the text does not parse even after repair.
    """
    if repair:
        from ..fol.tptp_repair import repair_tptp_formula

        result = repair_tptp_formula(text)
        if result.ok and result.formula is not None:
            return to_chemlog_names(result.formula)
    return to_chemlog_names(parse_tptp_formula(text))
