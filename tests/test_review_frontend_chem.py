"""The chemical vocabulary: what a formula can name, what is renamed, and what a molecule is.

A structure interprets the hydrogen-count and charge predicate that each atom needs, so a formula
has to be able to name every one of them; a predicate that a quantifier binds is a variable and
no chemical symbol; and a text without an atom describes no structure. The molecules are small
enough to count by hand.
"""
import pytest

from unicode_logic_kit import MSFLParser, chem
from unicode_logic_kit.chem import _naming
from unicode_logic_kit.fol.nodes import (
    And, Atom, Iff, PredicateTerm, Quantifier, SecondOrderQuantifier, Variable)

X = Variable("x")


# ---------------------------------------------------------------------------
# The families with a member for every number
# ---------------------------------------------------------------------------

FAMILY = ["has_0_hs", "has_4_hs", "has_12_hs", "charge0", "charge_m1", "charge_m2", "charge_p3"]


@pytest.mark.parametrize("name", FAMILY)
def test_every_member_of_a_family_is_read_under_its_own_name(name):
    parsed = chem.parse_chemlog_tptp(f"?[X]: {name}(X)")
    assert parsed == Quantifier("∃", X, Atom(name, (X,)))
    assert chem.to_chemlog_names(chem.to_kit_names(parsed)) == parsed


@pytest.mark.parametrize("name, paper", [
    ("has_4_hs", "has4Hs"), ("has_12_hs", "has12Hs"), ("charge_m2", "charge_m2")])
def test_every_member_of_a_family_has_a_name_in_the_paper_scheme(name, paper):
    """The paper writes the hydrogen counts in camel case and the charges as ChemLog does."""
    assert chem.to_paper_naming(name) == paper and chem.to_chemlog_naming(paper) == name


@pytest.mark.parametrize("name", ["has_04_hs", "has_x_hs", "charge_m0", "Charge_x2", "lipid", "has_4_hs_"])
def test_a_name_that_no_molecule_needs_is_an_auxiliary_predicate(name):
    """The builder writes no leading zero, no negative zero and no other word."""
    kit = Atom(name[:1].upper() + name[1:], (X,))
    assert chem.to_chemlog_names(kit) == kit
    with pytest.raises(KeyError):
        chem.to_paper_naming(name)


@pytest.mark.parametrize("formula, smiles, holds", [
    ("?[X]: has_4_hs(X)", "C", True),            # methane: CH4
    ("?[X]: has_4_hs(X)", "[NH4+]", True),       # ammonium: NH4+
    ("?[X]: has_4_hs(X)", "CC", False),          # ethane: two CH3
    ("?[X]: charge_m2(X)", "[O-2]", True),       # the oxide ion
    ("?[X]: charge_m2(X)", "[O-]C", False),      # methanolate has one negative charge
])
def test_a_formula_about_a_family_is_evaluated(formula, smiles, holds):
    pytest.importorskip("rdkit")
    from unicode_logic_kit.mcp.chem_tools import check_molecule

    if holds:
        assert check_molecule(formula, smiles)["holds"] is True
    else:
        # The structure has no atom of that kind, so the predicate is no part of it.
        answer = check_molecule(formula, smiles)
        assert answer.get("holds") is not True


# ---------------------------------------------------------------------------
# Free and bound predicates
# ---------------------------------------------------------------------------

_second = MSFLParser(second_order=True).parse
_third = MSFLParser(third_order=True).parse


class TestOnlyFreeSymbolsAreChemical:
    def test_a_bound_predicate_keeps_its_name(self):
        # Some property has an instance and a counterexample: nothing about carbon.
        formula = _second("∃C (∃x C(x) ∧ ∃x ¬C(x))")
        assert chem.to_chemlog_names(formula) == formula

    def test_the_free_symbols_beside_it_are_renamed(self):
        formula = _second("∃C ∀x (C(x) ↔ O(x))")
        assert chem.to_chemlog_names(formula) == SecondOrderQuantifier(
            "∃", "C", 1, Quantifier("∀", X, Iff(Atom("C", (X,)), Atom("o", (X,)))))

    def test_a_free_symbol_outside_the_scope_is_renamed(self):
        formula = _second("(∃C ∃x C(x)) ∧ ∃x C(x)")
        renamed = chem.to_chemlog_names(formula)
        assert renamed.left == formula.left
        assert renamed.right == Quantifier("∃", X, Atom("c", (X,)))

    def test_a_predicate_in_argument_position_is_the_same_symbol(self):
        formula = _third("Positive(C) ∧ ∃x C(x)")
        assert chem.to_chemlog_names(formula) == And(
            Atom("Positive", (PredicateTerm("c"),)), Quantifier("∃", X, Atom("c", (X,))))
        bound = _third("∃C (Positive(C) ∧ ∃x C(x))")
        assert chem.to_chemlog_names(bound) == bound

    def test_no_renamed_symbol_is_captured(self):
        """In ``∃C ∀x (C(x) ∧ c(x))`` the bound C and the carbon predicate c are two. The kit
        spelling of c is C, so the bound one has to give way."""
        formula = SecondOrderQuantifier(
            "∃", "C", 1, Quantifier("∀", X, And(Atom("C", (X,)), Atom("c", (X,)))))
        renamed = chem.to_kit_names(formula)
        body = renamed.formula.formula
        assert renamed.predicate not in ("C", "c")
        assert body.left == Atom(renamed.predicate, (X,)) and body.right == Atom("C", (X,))

    def test_spans_go_with_a_renamed_binder(self):
        """The rename keeps the shape of the tree, so each node keeps its span."""
        text = "∃C ∀x (C(x) ↔ O(x))"
        read = MSFLParser(second_order=True).parse_with_spans(text)
        renamed, spans = chem.to_chemlog_names_with_spans(read.formula, read.spans)
        oxygen = renamed.formula.formula.right
        span = spans.for_node(oxygen).extent
        assert oxygen == Atom("o", (X,)) and text[span.start:span.end] == "O(x)"

    def test_the_tool_simplifies_what_it_was_given(self):
        from unicode_logic_kit.mcp.chem_tools import simplify_definition

        answer = simplify_definition("∃C (∃x C(x) ∧ ∃x ¬C(x))", dialect="second_order")
        assert answer["before_unicode"] == "∃C (∃x C(x) ∧ ∃x ¬C(x))"


# ---------------------------------------------------------------------------
# Molecules
# ---------------------------------------------------------------------------

class TestATextWithoutAnAtomIsNoMolecule:
    @pytest.fixture(autouse=True)
    def _rdkit(self):
        pytest.importorskip("rdkit")

    def test_it_is_refused_by_name(self):
        with pytest.raises(ValueError, match="no atom"):
            chem.mol_to_structure("")

    def test_an_empty_molecule_object_is_refused_too(self):
        from rdkit import Chem

        with pytest.raises(ValueError, match="no atom"):
            chem.mol_to_structure(Chem.MolFromSmiles(""))

    def test_it_is_no_match_of_a_negative_definition(self):
        # "Has no nitrogen" holds of ethanol and not of methylamine. The empty text is an error
        # of its row and counts as neither.
        from unicode_logic_kit.mcp.chem_tools import check_molecules

        rows = check_molecules("~ ?[X]: n(X)", ["", "CCO", "CN"])["results"]
        assert [row.get("holds") for row in rows] == [None, True, False]


class TestARingSizeIsTheSizeOfARing:
    """Norbornane is a six-membered cycle bridged by one atom. Its smallest rings are the two
    five-membered ones; the cycle of six around both of them is no ring of its own."""

    def test_the_cycle_around_two_rings_does_not_count(self):
        pytest.importorskip("rdkit")
        norbornane = chem.mol_to_structure("C1CC2CCC1C2")
        five = [a for a in norbornane.domain if norbornane.holds("in_ring_of_size_5", (a,))]
        six = [a for a in norbornane.domain if norbornane.holds("in_ring_of_size_6", (a,))]
        assert len(norbornane.domain) == 7 and len(five) == 7 and six == []

    def test_cyclohexane_is_a_ring_of_six(self):
        pytest.importorskip("rdkit")
        cyclohexane = chem.mol_to_structure("C1CCCCC1")
        assert all(cyclohexane.holds("in_ring_of_size_6", (a,)) for a in cyclohexane.domain)


@pytest.mark.parametrize("naming", ["chemlogg", "", None, "Paper"])
def test_an_unknown_naming_scheme_is_the_callers_mistake_and_not_the_molecules(naming):
    pytest.importorskip("rdkit")
    cache = chem.StructureCache()
    with pytest.raises(ValueError, match="unknown naming"):
        cache.structure_for("CCO", naming=naming)
    with pytest.raises(ValueError, match="unknown naming"):
        chem.mol_to_structure("CCO", naming=naming)


# ---------------------------------------------------------------------------
# One table of the vocabulary
# ---------------------------------------------------------------------------

def test_the_groups_are_a_partition_of_the_signature():
    names = [name for group in chem.CHEMLOG_GROUPS.values() for name in group]
    assert len(names) == len(set(names)) == 40
    assert set(names) == set(chem.CHEMLOG_SIGNATURE.predicates)


def test_the_atom_types_are_the_elements_the_builder_takes():
    pytest.importorskip("rdkit")
    for symbol, letter in _naming.ELEMENT_LETTERS.items():
        if symbol != "H":                     # hydrogen is counted on its atom, never an element
            structure = chem.mol_to_structure(f"[{symbol}]")
            assert structure.holds(letter, (structure.domain[0],)), symbol


# ---------------------------------------------------------------------------
# Deep definitions
# ---------------------------------------------------------------------------

def test_a_definition_with_every_pairwise_inequality_is_read():
    """Forty carbons and their 40·39/2 = 780 inequalities, as a chain of conjunctions."""
    from unicode_logic_kit.mcp.chem_tools import simplify_definition

    names = [f"A{i}" for i in range(40)]
    parts = [f"c({n})" for n in names]
    parts += [f"{a}!={b}" for i, a in enumerate(names) for b in names[i + 1:]]
    answer = simplify_definition(f"?[{','.join(names)}]: ({' & '.join(parts)})")
    assert answer["ok"] is True and answer["removed_count"] == 780
