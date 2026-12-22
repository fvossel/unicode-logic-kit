"""Shared infrastructure for NL/FOL dataset adapters (:mod:`folio`, :mod:`malls`).

This module defines the one example shape every dataset adapter normalises
into (:class:`DatasetExample`), a small provenance registry
(:data:`DATASET_INFO`), and the self-audit mechanic (:func:`audit_examples`)
that a caller uses to find defective *gold* formulas in a dataset BEFORE
trusting them as an evaluation reference — an LLM-authored or crowd-annotated
FOL string can itself be unparseable or ill-formed, and treating it as ground
truth without checking would silently corrupt every metric computed against
it.

Design notes:

* :class:`DatasetExample` is deliberately dataset-agnostic: FOLIO's
  premises/conclusion/label entailment shape and MALLS's single
  NL-statement/FOL-formula translation pairs both fit the same fields (see
  each adapter module's docstring for its exact field mapping).
* Parsing is LAZY and never raises: :meth:`DatasetExample.parse_premises` /
  :meth:`DatasetExample.parse_conclusion` call
  :func:`unicode_logic_kit.api.parse_any` only when invoked (loading a dataset
  of thousands of examples must not eagerly parse every one), and return
  :class:`~unicode_logic_kit.api.ParseResult` objects — a parse failure is
  reported, never swallowed or turned into an exception.
* ``known_bad`` is a CURATED flag an adapter sets from a caller-supplied
  ``known_bad_ids`` set (e.g. IDs a human or a prior audit run identified as
  having a broken gold annotation). It is independent of
  :func:`audit_examples`, which is the AUTOMATED detector: the two are meant
  to be cross-checked against each other, not conflated.
"""

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Callable, Dict, Iterable, List, Optional, Set, Tuple

if TYPE_CHECKING:                                   # pragma: no cover - typing only
    from ...api import CheckResult, ParseResult
    from ...fol.nodes import Node

__all__ = ["DatasetExample", "DATASET_INFO", "audit_examples"]


# ---------------------------------------------------------------------------
# DatasetExample
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DatasetExample:
    """One normalised NL/FOL example from any adapter in this subpackage.

    Fields:
        id: a stable identifier. Adapters use the dataset's own ID field when
            the source data provides one, otherwise a positional fallback
            (documented per adapter) — never ``None``, so examples are always
            addressable (e.g. for ``known_bad_ids``).
        nl_premises: natural-language premise sentences, in source order.
            Empty for datasets with no premise/conclusion structure (e.g.
            MALLS — see its adapter module for the field-mapping rationale).
        fol_premises: the gold FOL premise strings, in the SAME order as
            ``nl_premises`` (index ``i`` of one corresponds to index ``i`` of
            the other). Left as raw strings, not parsed, until
            :meth:`parse_premises` is called.
        nl_conclusion / fol_conclusion: the natural-language / FOL conclusion
            (entailment datasets), or the single NL statement / FOL formula
            being translated (translation-pair datasets). ``None`` when the
            dataset has no conclusion slot at all.
        label: the gold entailment label (dataset-specific vocabulary, e.g.
            FOLIO's ``"True"``/``"False"``/``"Uncertain"``), or ``None`` for
            datasets without one (e.g. MALLS).
        known_bad: True iff this example's ``id`` was passed in the loader's
            ``known_bad_ids`` — a caller-curated "do not trust this gold
            annotation" flag, set at load time and never inferred here.
        meta: adapter-specific leftover fields from the source record (e.g.
            FOLIO's ``source``/``story-id``, or a synthetic-fixture marker),
            kept as a plain JSON-compatible dict so nothing from the original
            record is silently discarded.
    """

    id: str
    nl_premises: Tuple[str, ...]
    fol_premises: Tuple[str, ...]
    nl_conclusion: Optional[str]
    fol_conclusion: Optional[str]
    label: Optional[str]
    known_bad: bool
    meta: dict = field(default_factory=dict)

    def parse_premises(self) -> Tuple["ParseResult", ...]:
        """Parse every ``fol_premises`` string, lazily, in order.

        Uses :func:`unicode_logic_kit.api.parse_any` (dialect auto-detection);
        each element of the returned tuple is that call's
        :class:`~unicode_logic_kit.api.ParseResult` UNCHANGED — a parse failure
        shows up as ``ok=False`` with its ``errors``, never as an exception
        and never silently dropped.
        """
        from ... import api           # lazy: avoid import-time cost/cycles

        return tuple(api.parse_any(p) for p in self.fol_premises)

    def parse_conclusion(self) -> Optional["ParseResult"]:
        """Parse ``fol_conclusion``, lazily — ``None`` iff there is none.

        Returns the raw :class:`~unicode_logic_kit.api.ParseResult` (so a parse
        failure is visible via ``ok=False``/``errors``), or ``None`` when this
        example carries no conclusion/target formula at all (a different
        thing from a formula that failed to parse).
        """
        if self.fol_conclusion is None:
            return None
        from ... import api           # lazy: avoid import-time cost/cycles

        return api.parse_any(self.fol_conclusion)

    def to_dict(self) -> dict:
        """Serialise to a JSON-compatible dict (all fields, names as keys)."""
        return {
            "id": self.id,
            "nl_premises": list(self.nl_premises),
            "fol_premises": list(self.fol_premises),
            "nl_conclusion": self.nl_conclusion,
            "fol_conclusion": self.fol_conclusion,
            "label": self.label,
            "known_bad": self.known_bad,
            "meta": self.meta,
        }


# ---------------------------------------------------------------------------
# What the loaders share
# ---------------------------------------------------------------------------

def string_list(record: dict, key: str, where: str) -> Tuple[str, ...]:
    """The list of strings in field ``key`` of ``record``, as a tuple; ``()`` when it is absent
    or ``null``.

    A string is iterable too, so a field that holds one where a list belongs (a CSV cell that
    was never decoded, premises joined by newlines) would silently become a list of its
    letters. The field is therefore checked, not converted.

    Raises:
        ValueError: the field holds anything but a list of strings. The message starts with
            ``where`` (the loader and the line) and names the field.
    """
    value = record.get(key)
    if value is None:
        return ()
    if not isinstance(value, (list, tuple)):
        raise ValueError(
            f"{where}: field {key!r} must be a list of strings, got {type(value).__name__} "
            f"{value!r:.80}")
    for position, item in enumerate(value):
        if not isinstance(item, str):
            raise ValueError(
                f"{where}: field {key!r} must be a list of strings, but item {position} is "
                f"{type(item).__name__} {item!r:.80}")
    return tuple(value)


class NameTable:
    """The names of ONE example, from the spelling of the source to the spelling in the kit.

    A converter that maps names of a dataset to names the kit reads must keep different names
    different, over the whole example and over the names it leaves alone as well: a name that
    is legal as it is has taken its spelling. Each adapter says how it spells a name; this table
    says whether the spelling is free. There is one table per namespace (``"predicate"``,
    ``"constant"``, …), because the kit tells a predicate from a term by its position.
    """

    def __init__(self, adapter: str) -> None:
        self._adapter = adapter
        self._source_of: Dict[str, Dict[str, str]] = {}

    def copy(self) -> "NameTable":
        """A table that knows the same names and is extended on its own."""
        other = NameTable(self._adapter)
        other._source_of = {space: dict(names) for space, names in self._source_of.items()}
        return other

    def claim(self, namespace: str, source: str, target: str) -> str:
        """Record that ``source`` is spelled ``target``, and return ``target``.

        Raises:
            ValueError: another name of the example is spelled ``target`` already.
        """
        owner = self._source_of.setdefault(namespace, {}).setdefault(target, source)
        if owner != source:
            raise ValueError(
                f"{self._adapter}: {namespace} names {owner!r} and {source!r} would both end up "
                f"as {target!r}: the renaming must stay injective, so this example cannot be "
                "converted.")
        return target

    def spell_apart(self, namespace: str, sources: Iterable[str],
                    is_legal: Callable[[str], bool], spell: Callable[[str], str]) -> Dict[str, str]:
        """``{source: target}`` for all names of the example at once, two names never alike.

        A name that ``is_legal`` as it stands keeps its spelling. Every other one is spelled by
        ``spell``, with a number behind it where that spelling is taken.
        """
        names = list(dict.fromkeys(sources))
        spelled = {name: self.claim(namespace, name, name) for name in names if is_legal(name)}
        taken: Set[str] = set(self._source_of.get(namespace, ()))
        for name in names:
            if name not in spelled:
                base, number = spell(name), 2
                target = base
                while target in taken:
                    target, number = f"{base}{number}", number + 1
                taken.add(target)
                spelled[name] = self.claim(namespace, name, target)
        return spelled

    def changed(self, namespace: str) -> Dict[str, str]:
        """``{source: target}`` for the names whose spelling changed, in the order they were met."""
        return {source: target for target, source in self._source_of.get(namespace, {}).items()
                if source != target}


def not_first_order(formula: "Node") -> Optional[str]:
    """Why ``formula`` is no first-order formula, or ``None`` when it is one.

    A text that :func:`unicode_logic_kit.api.parse_any` accepts need not be first-order: it tries the
    modes of the kit one after the other, and a gold formula with a capitalised constant,
    ``Cat(Tom)``, is refused by the first-order mode and read by the third-order one, as a
    predicate ``Cat`` of the PREDICATE ``Tom``. So an adapter whose gold is first-order asks what
    was read, not only whether something was.

    Lambda terms are not looked at: an application that is left in a gold formula is a defect of
    its own, which :func:`unicode_logic_kit.api.check` reports.
    """
    from ...fol import nodes as n     # lazy: avoid import-time cost/cycles

    first_order = (n.Atom, n.Not, n.And, n.Or, n.Xor, n.Implies, n.Iff, n.Contrast, n.Quantifier,
                   n.SortedQuantifier, n.Count, n.SortedCount, n.Cardinality, n.SortedCardinality,
                   n.Variable, n.Constant, n.SortedConstant, n.Number, n.Function, n.Measure,
                   n.Lambda, n.LambdaVar, n.Application)
    for node in formula.walk():
        if isinstance(node, n.PredicateTerm):
            return (f"{node.name!r} stands in argument position and reads as a predicate there, "
                    f"which makes the formula third-order; the constant of that name is written in "
                    f"quotes ('{node.name}')")
        if not isinstance(node, first_order):
            return f"{type(node).__name__} is no first-order construct"
    return None


# ---------------------------------------------------------------------------
# Provenance registry
# ---------------------------------------------------------------------------

#: Dataset name -> provenance dict (``license``, ``source_url``,
#: ``citation_hint``). Populated by each adapter module at import time via
#: :func:`_register_dataset_info` so this dict never drifts from the loader
#: that actually claims to implement it. Verified against the primary sources
#: named in each adapter's module docstring — nothing here is guessed.
DATASET_INFO: Dict[str, dict] = {}


def _register_dataset_info(name: str, *, license: str, source_url: str,
                           citation_hint: str) -> None:
    """Record ``name``'s provenance in :data:`DATASET_INFO` (adapter-internal)."""
    DATASET_INFO[name] = {
        "license": license,
        "source_url": source_url,
        "citation_hint": citation_hint,
    }


# ---------------------------------------------------------------------------
# audit_examples — the self-audit mechanic
# ---------------------------------------------------------------------------

def _check_result_defects(check_result: "CheckResult", field_name: str,
                          index: Optional[int]) -> List[dict]:
    """Expand one failing :class:`~unicode_logic_kit.api.CheckResult` into
    per-aspect defect dicts (a formula can fail more than one aspect at once,
    e.g. an unbound variable AND an arity conflict, so this can return more
    than one entry for a single formula).
    """
    defects: List[dict] = []
    if not check_result.is_closed:
        defects.append({
            "kind": "free_variables", "field": field_name, "index": index,
            "detail": list(check_result.free_variables),
        })
    if not check_result.arity_consistent:
        defects.append({
            "kind": "arity_conflict", "field": field_name, "index": index,
            "detail": list(check_result.arity_conflicts),
        })
    if check_result.has_lambdas:
        defects.append({
            "kind": "residual_lambda", "field": field_name, "index": index,
            "detail": None,
        })
    return defects


def _example_defects(example: DatasetExample, formulas: List["Node"]) -> List[dict]:
    """The defects no single formula shows: they lie between the formulas of the example, or
    between the formulas and the sentences.

    ``formulas`` are the ones that parsed. A symbol that one formula alone uses at two arities is
    reported with that formula and is not repeated here.
    """
    from ...fol.signature import inventory_of    # lazy: avoid import-time cost/cycles

    defects: List[dict] = []
    if example.fol_premises and len(example.fol_premises) != len(example.nl_premises):
        defects.append({
            "kind": "premise_count_mismatch", "field": "example", "index": None,
            "detail": {"nl_premises": len(example.nl_premises),
                       "fol_premises": len(example.fol_premises)}})
    together: Dict[Tuple[str, str], Set[int]] = {}
    within: Set[Tuple[str, str]] = set()
    for formula in formulas:
        predicates, functions, _constants = inventory_of(formula)
        for namespace, symbols in (("func", functions), ("pred", predicates)):
            own: Dict[str, Set[int]] = {}
            for name, arity in symbols:
                own.setdefault(name, set()).add(arity)
            for name, arities in own.items():
                together.setdefault((namespace, name), set()).update(arities)
                if len(arities) > 1:
                    within.add((namespace, name))
    conflicts = [{"namespace": namespace, "symbol": name, "arities": sorted(arities)}
                 for (namespace, name), arities in sorted(together.items())
                 if len(arities) > 1 and (namespace, name) not in within]
    if conflicts:
        defects.append({"kind": "arity_conflict", "field": "example", "index": None,
                        "detail": conflicts})
    return defects


def audit_examples(examples: Iterable[DatasetExample], *,
                   max_examples: Optional[int] = None) -> List[dict]:
    """Self-audit a batch of examples: which gold FOL strings are broken?

    This is the mechanic for finding defective gold annotations WITHOUT any
    external reference — it only requires that a gold formula (a) parses as
    first-order logic, (b) is well-formed (closed, arity-consistent, lambda-free), and
    (c) fits the rest of its example: as many ``fol_premises`` as ``nl_premises`` (where
    there are any), and one arity per symbol over all formulas. All of that is
    decided by :func:`unicode_logic_kit.api.parse_any` /
    :func:`unicode_logic_kit.api.check` and by counting. Two spellings of what is meant as one
    predicate are two predicates to it. It does NOT check the entailment ``label``
    itself (that would need a prover run over the whole premise set, a
    heavier and separately-scoped operation).

    Args:
        examples: any iterable of :class:`DatasetExample` (a generator from a
            loader is fine — nothing here requires a materialised list).
        max_examples: stop after auditing this many examples (``None`` audits
            everything). Useful for a quick pass over a large dataset.

    Returns:
        A ``list[dict]``, one entry per audited example, in input order, each
        JSON-compatible:

        * ``id`` / ``known_bad``: copied from the example, for cross-checking
          the automated finding against any curated flag.
        * ``all_parsed``: True iff every ``fol_premises`` string and (if
          present) ``fol_conclusion`` parsed successfully — answers "parsen
          alle FOL-Strings?".
        * ``all_checked``: True iff every formula that DID parse is first-order
          and also passed :func:`~unicode_logic_kit.api.check` (``check().ok``);
          vacuously True if nothing parsed. Independent of ``all_parsed`` — a
          formula that fails to parse contributes nothing here, only to
          ``all_parsed``.
        * ``ok``: no defect of any kind (``not defects``).
        * ``defects``: the collected defect classes, each
          ``{"kind": ..., "field": "premises"|"conclusion"|"example",
          "index": int|None, "detail": ...}``. ``kind`` is one of
          ``"unparseable"``, ``"not_first_order"`` (:func:`not_first_order`),
          ``"free_variables"``, ``"arity_conflict"``, ``"residual_lambda"``,
          and, for the example as a whole (``field == "example"``),
          ``"premise_count_mismatch"`` or again ``"arity_conflict"`` (a symbol
          that two formulas use at different arities).
          ``index`` is the position within ``fol_premises`` for that field, and
          ``None`` for the (singular) conclusion and for the example.
    """
    from ... import api           # lazy: avoid import-time cost/cycles

    reports: List[dict] = []
    for i, example in enumerate(examples):
        if max_examples is not None and i >= max_examples:
            break

        defects: List[dict] = []
        all_parsed = True
        all_checked = True
        formulas: List["Node"] = []

        results: List[Tuple[str, Optional[int], "ParseResult"]] = [
            ("premises", idx, pr) for idx, pr in enumerate(example.parse_premises())]
        conclusion_result = example.parse_conclusion()
        if conclusion_result is not None:
            results.append(("conclusion", None, conclusion_result))
        for field_name, index, parsed in results:
            if parsed.formula is None:
                all_parsed = False
                message = parsed.errors[-1]["message"] if parsed.errors else "unparseable"
                defects.append({"kind": "unparseable", "field": field_name,
                                "index": index, "detail": message})
                continue
            formulas.append(parsed.formula)
            misread = not_first_order(parsed.formula)
            if misread is not None:
                all_checked = False
                defects.append({"kind": "not_first_order", "field": field_name,
                                "index": index, "detail": misread})
            cr = api.check(parsed.formula)
            if not cr.ok:
                all_checked = False
                defects.extend(_check_result_defects(cr, field_name, index))
        defects.extend(_example_defects(example, formulas))

        reports.append({
            "id": example.id,
            "known_bad": example.known_bad,
            "all_parsed": all_parsed,
            "all_checked": all_checked,
            "ok": not defects,
            "defects": defects,
        })
    return reports
