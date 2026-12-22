r"""Shared scaffolding for the deep / maximal-shallow / minimal-shallow embeddings.

This subpackage reproduces, per non-classical object logic, the three faithful
HOL embeddings of Benzmüller, *Faithful Logic Embeddings in HOL — Deep and
Shallow* (arXiv:2502.19311v3) and the **machine-checked faithfulness proofs**
between them:

- a **deep** embedding (the object syntax as an Isabelle ``datatype`` with a
  recursive ``primrec`` truth predicate ``truthD``), enabling reasoning *about*
  the object logic (induction over formula structure, meta-theorems);
- a **maximal (heavyweight) shallow** embedding (formulas as predicates with
  *every* semantic parameter explicit, ``... \<Rightarrow> w \<Rightarrow> bool``);
- a **minimal (lightweight) shallow** embedding (the accessibility structure and
  valuation fixed as metalogical ``consts``, formulas as ``w \<Rightarrow> bool``) — the
  variant the paper found automates best, and the style of the toolkit's existing
  :mod:`unicode_logic_kit.hol.isabelle_modal` decision path;
- and the ``primrec`` mappings ``dpToMax`` / ``dpToMin`` plus the theorems
  ``faithful1a/1b`` (deep \<leftrightarrow> maximal), ``faithful2/3`` (deep/maximal
  \<leftrightarrow> minimal in the fixed model) and ``sound_min``, each closed by a
  one-line ``induct`` proof.

The toolkit only *emits* these theories. With a local Isabelle/HOL they are
**machine-verified** end to end via
:func:`unicode_logic_kit.hol.isabelle_runner.check_theory` (exit 0 \<Longrightarrow>
Isabelle's kernel discharged every ``induct`` proof); this is what the
Isabelle-gated tests assert. Without Isabelle, the emitted text still has a fixed,
tested structure. The stack targets the **propositional / schematic** fragment,
where induction over the syntax datatype applies; the *quantified* decision path
stays in :mod:`unicode_logic_kit.hol.isabelle_modal`.
"""

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple, Type

from unicode_logic_kit.fol.nodes import Node, Atom, Iff, Xor, Variable, Quantifier
from unicode_logic_kit.fol._atom_keys import AtomKeys
from unicode_logic_kit.fol._truth_constants import refuse_truth_constants
from unicode_logic_kit.hol._names import NamePool, is_isabelle_theory_name, isabelle_word
from unicode_logic_kit.semantics._modal_reject import reject_equality_in

#: Why a deep embedding refuses the TPTP constants ``$true`` / ``$false``: its
#: formula datatype has a constructor for an atom and one per connective, and none
#: for a truth constant, so the only reading it could give one is an unrelated letter.
NO_CONSTANT_WHY = (
    "the deep embedding's formula datatype has constructors for atoms and "
    "connectives only, none for a truth constant, and an atom named $true would "
    "be a letter that is neither true nor false")


#: Why a deep embedding refuses an identity atom (the parts of
#: :func:`~unicode_logic_kit.semantics._modal_reject.reject_equality`'s refusal).
_EQUALITY_ROUTE = "the propositional deep embeddings"
_EQUALITY_ATOM_READING = (
    "an atom is a constant of the signature type s, named by its text, and no term is interpreted")
_EQUALITY_INSTEAD = (
    "Write a propositional letter for the identity, or decide identity with "
    "unicode_logic_kit.fol.qml.qml_is_valid (rigid identity over the object domain).")


def sanitize_atom(name: str) -> str:
    """The Isabelle constant of a propositional-atom label: ``p_`` and its word (``p_P_a`` for ``P(a)``).

    The word is :func:`~unicode_logic_kit.hol._names.isabelle_word`, so it is ASCII and has no
    underscore at the end. The prefix keeps the constant off every name of the theory it is
    declared in. Distinct atoms get distinct ``consts`` of the shared signature type ``s``; the
    resolver (:class:`AtomConsts`) keeps the mapping injective so two source atoms
    that sanitise alike do not collapse.
    """
    word = isabelle_word(str(name), lead="p_")
    return word if word.startswith("p_") else "p_" + word


@dataclass
class AtomConsts:
    """Injective map from propositional-atom label to an Isabelle ``s`` constant.

    Encoders call :meth:`letter` (or :meth:`name`) while walking a formula; :meth:`decls` then
    yields the ``consts NAME :: "s"`` declarations for exactly the atoms that occurred. Two maps
    of one theory share its names when they share one ``pool``.
    """

    pool: NamePool = field(default_factory=NamePool)
    _by_label: Dict[str, str] = field(default_factory=dict)
    _keys: Optional[AtomKeys] = None

    @property
    def _used(self) -> set:
        """The names that are taken. Assigning the set of another map (``consts._used =
        atoms._used``) makes the two keep off each other's names, as one ``pool`` does."""
        return self.pool.used

    @_used.setter
    def _used(self, names: set) -> None:
        self.pool.used = names

    def name(self, label: str) -> str:
        """The constant naming propositional atom ``label`` (stable, de-collided)."""
        if label not in self._by_label:
            # ``self`` tells the labels of two maps on one pool apart: a predicate and an object
            # constant of one spelling are two symbols.
            self._by_label[label] = self.pool.name((id(self), label), sanitize_atom(label))
        return self._by_label[label]

    def letter(self, atom: Atom, route: str) -> str:
        """The constant of the propositional letter that ``atom`` is, on behalf of ``route``.

        A letter is named by the text of its atom. Two different atoms can have one text
        (``P(f(a))`` with a function and with the constant named ``f(a)``), and one constant for
        both would make ``P(f(a)) → P('f(a)')`` a tautology, so such a pair is refused by name, over
        all the formulas that are encoded with this map.
        """
        if self._keys is None:
            self._keys = AtomKeys(route, "refuse")
        return self.name(self._keys.key(atom))

    def decls(self, typ: str = "s") -> List[str]:
        """``consts`` lines for every atom constant handed out (sorted, stable).

        ``typ`` is the Isabelle type ascribed to each constant. It defaults to the
        signature type ``s`` the deep embeddings index their valuation by; a shallow
        decision theory that has no separate valuation passes the world-predicate
        type instead.
        """
        return [f'consts {c} :: "{typ}"' for c in sorted(self._by_label.values())]


def theory_name_ok(name: str) -> bool:
    """True if ``name`` is a legal Isabelle theory name
    (:func:`~unicode_logic_kit.hol._names.is_isabelle_theory_name`)."""
    return is_isabelle_theory_name(name)


def _atom_is_propositional(node: Atom) -> bool:
    """True unless an argument carries a :class:`Variable` (⇒ genuinely first-order)."""
    return not any(isinstance(n, Variable) for a in node.args for n in a.walk())


def encode_letter(atom: Atom, atoms: AtomConsts, logic: str) -> str:
    """The deep term ``(Atm c)`` of a ground atom, or a refusal by name.

    Refused are the atoms a propositional datatype has no reading of: ``$true`` / ``$false``, an
    identity (as letters, ``a = b`` and ``a ≠ b`` would have nothing to do with each other), a
    comparison of a cardinality, and an atom with a variable.
    """
    refuse_truth_constants([atom], logic, NO_CONSTANT_WHY)
    reject_equality_in(atom, logic, _EQUALITY_ROUTE, atom_reading=_EQUALITY_ATOM_READING,
                       instead=_EQUALITY_INSTEAD)
    if not _atom_is_propositional(atom):
        raise NotImplementedError(
            f"{logic}: atom with a free variable is first-order; the deep "
            "embedding is propositional.")
    return f"(Atm {atoms.letter(atom, logic)})"


def encode_deep(formula: Node, atoms: AtomConsts,
                ctors: Dict[Type[Node], Tuple[str, int]], *,
                logic: str, allow_xor: bool = True) -> str:
    r"""Encode a **propositional** formula as a deep datatype term.

    Shared by the per-logic encoders. ``ctors`` maps a toolkit node type to its deep
    constructor name and arity (1 ⇒ ``.formula`` child, 2 ⇒ ``.left`` / ``.right``);
    each distinct ground atom becomes an ``s`` constant collected into ``atoms``.
    ``Xor`` desugars to ``NegD (IffD ...)`` when ``allow_xor``. Raises
    :class:`NotImplementedError` on a quantifier, a free variable, an identity atom, two
    different atoms that print alike, or any node type absent from ``ctors`` — the deep embedding
    is propositional.
    """
    if isinstance(formula, Atom):
        return encode_letter(formula, atoms, logic)
    if isinstance(formula, (Quantifier, Variable)):
        raise NotImplementedError(
            f"{logic}: quantifiers/variables are first-order; the deep embedding is "
            "propositional.")
    if isinstance(formula, Xor):
        if not (allow_xor and Iff in ctors):
            raise NotImplementedError(f"{logic}: Xor is not supported.")
        left = encode_deep(formula.left, atoms, ctors, logic=logic, allow_xor=allow_xor)
        right = encode_deep(formula.right, atoms, ctors, logic=logic, allow_xor=allow_xor)
        return f"(NegD (IffD {left} {right}))"
    spec = ctors.get(type(formula))
    if spec is None:
        if type(formula).__name__ == "Nominal":
            raise NotImplementedError(
                f"{logic}: a bare lowercase name parses as a hybrid-logic NOMINAL in "
                "modal mode, not a propositional atom. Write atoms as 0-ary predicates "
                "(e.g. P()) or build Atom nodes directly.")
        raise NotImplementedError(
            f"{logic}: unsupported node type {type(formula).__name__} "
            "(the deep embedding covers the propositional fragment only). For "
            "the full modal family — epistemic/doxastic/assertive/bouletic, "
            "deontic, temporal incl. Until/Since, hybrid — use "
            "hol.isabelle_modal.to_isabelle_modal / isabelle_decide_modal or "
            "hol.thf_modal.to_thf_modal_full instead.")
    name, arity = spec
    if arity == 1:
        inner = encode_deep(formula.formula, atoms, ctors, logic=logic, allow_xor=allow_xor)
        return f"({name} {inner})"
    left = encode_deep(formula.left, atoms, ctors, logic=logic, allow_xor=allow_xor)
    right = encode_deep(formula.right, atoms, ctors, logic=logic, allow_xor=allow_xor)
    return f"({name} {left} {right})"


def wrap_theory(theory_name: str, body: str, extra: str = "") -> str:
    """Wrap a verified theory ``body`` in ``theory <name> imports Main begin ... end``."""
    if not theory_name_ok(theory_name):
        raise ValueError(f"illegal theory name {theory_name!r}.")
    parts = [f"theory {theory_name}", "  imports Main", "begin", "", body, ""]
    if extra:
        parts.append(extra)
    parts.append("end")
    return "\n".join(parts) + "\n"


def formula_section(term: str, atoms: AtomConsts, datatype: str) -> str:
    """The ``consts`` + ``definition example`` block grounding a concrete formula."""
    lines = ["", "section \\<open>A concrete embedded formula\\<close>", ""]
    lines += atoms.decls()
    lines.append(f'definition example :: {datatype} where "example = {term}"')
    return "\n".join(lines)
