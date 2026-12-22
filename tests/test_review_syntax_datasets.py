"""The dataset adapters keep what the data says: names apart, lists as lists, answers as far as they go."""

import json

import pytest

from unicode_logic_kit import api
from unicode_logic_kit.eval.datasets import (
    DatasetExample, audit_examples, load_c3po, load_folio, load_logicnli, load_pmb, load_prontoqa,
    load_proofwriter_structured, load_willow,
)
from unicode_logic_kit.eval.datasets import fracas, logicbench, pfolio, prontoqa, proverqa
from unicode_logic_kit.eval.datasets._proofwriter_proof import Leaf, Or, parse_all_proofs
from unicode_logic_kit.eval.datasets.proofwriter import (
    parse_proofwriter_representation, solve_structured_example,
)
from unicode_logic_kit.eval.datasets.proverqa import convert_proverqa_formulas
from unicode_logic_kit.eval.datasets.willow import repair_willow_formula


def example(premises=(), conclusion=None, nl=None, **meta):
    nl = tuple(f"premise {i}" for i in range(len(premises))) if nl is None else tuple(nl)
    return DatasetExample("e", nl, tuple(premises), "conclusion", conclusion, None, False, meta)


def write(tmp_path, *records):
    path = tmp_path / "data.jsonl"
    path.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in records), encoding="utf-8")
    return path


# ---------------------------------------------------------------------------
# A bounded answer names its bound
# ---------------------------------------------------------------------------

TRANSLATION = {
    "short": "Cat(tom) ∧ Dog(rex)",
    "long": ("Cat(tom) ∧ Dog(rex) ∧ Small(tom) ∧ Big(rex) ∧ Likes(tom, rex) ∧ Chases(rex, tom) "
             "∧ Near(tom, rex)"),
    "Is tom a dog?": "Dog(tom)", "Is tom a cat?": "Cat(tom)"}


def non_monotonic(context, question):
    return DatasetExample("e", (context,), (), question, None, "no", False,
                          {"task": "BQA", "logic_type": logicbench.NM_LOGIC_TYPE})


# Over {0, 1} with tom = 0, rex = 1, each predicate holding of exactly what is stated is a minimal
# model, and Dog(tom) is false in it. Over {0} tom is rex, so there Dog(tom) is true.
# Interpretations of the long context at size k: k^2 for the constants, 2^k for each of the 4
# unary and 2^(k^2) for each of the 3 binary predicates. k = 1: 2^4 * 2^3 = 128;
# k = 2: 4 * 2^8 * 2^12 = 2^22, above the default cap of 2^20.

def test_a_yes_is_refused_when_a_domain_size_was_left_out():
    with pytest.raises(ValueError, match=r"domain size\(s\) \[2, 3, 4\] were not searched"):
        logicbench.solve_example(non_monotonic("long", "Is tom a dog?"), translate=TRANSLATION.get)
    # With the bound that WAS searched the answer is what it says: up to one element.
    result = logicbench.solve_example(non_monotonic("long", "Is tom a dog?"),
                                      translate=TRANSLATION.get, max_size=1)
    assert (result["predicted"], result["skipped_sizes"]) == ("yes", [])


def test_a_no_stands_and_says_which_sizes_were_left_out():
    # Interpretations of the short context: k^2 * 2^k * 2^k; k = 1: 4, k = 2: 64, k = 3: 576.
    result = logicbench.solve_example(non_monotonic("short", "Is tom a dog?"),
                                      translate=TRANSLATION.get, max_size=3, max_candidates=100)
    assert (result["predicted"], result["skipped_sizes"]) == ("no", [3])


def test_a_search_without_any_size_is_refused():
    # One element has 4 interpretations of the short context.
    with pytest.raises(ValueError, match="no domain size was searched"):
        logicbench.solve_example(non_monotonic("short", "Is tom a cat?"),
                                 translate=TRANSLATION.get, max_candidates=3)


def test_a_yes_over_all_sizes_is_given():
    result = logicbench.solve_example(non_monotonic("short", "Is tom a cat?"),
                                      translate=TRANSLATION.get, max_size=3)
    assert (result["predicted"], result["skipped_sizes"]) == ("yes", [])


# ---------------------------------------------------------------------------
# Two names stay two names
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("text", [
    "Loves(John, john) ∨ Tall(john) ∧ Old(john)",
    "Tall(john) ∧ ¬Tall(John)", "Tall(John) ∧ ¬Tall(john)",
    "Tall(mother(john)) ∧ ¬Tall(Mother(john))",
    "IOS(john) ∧ ¬iOS(john)",
])
def test_willow_refuses_to_merge_a_legal_name_with_a_repaired_one(text):
    # Tall(john) ∧ ¬Tall(John) is satisfiable with two people; as one name it is a contradiction.
    with pytest.raises(ValueError, match="injective"):
        repair_willow_formula(text)


def test_willow_repairs_what_does_not_collide():
    node, mapping = repair_willow_formula("Tall(john) ∧ ¬Tall(Mary) ∨ Old(Émile)")
    assert node.to_unicode_str() == "(Tall(john) ∧ ¬Tall(mary)) ∨ Old(émile)"
    assert mapping == {"predicates": {}, "terms": {"Mary": "mary", "Émile": "émile"}}


@pytest.mark.parametrize("texts", [("Tall(john)", "¬Tall(John)"), ("p_a(john)", "PA(john)")])
def test_proverqa_refuses_it_over_a_whole_example(texts):
    with pytest.raises(ValueError, match="injective"):
        convert_proverqa_formulas(texts)


def program(fact, rule, query="Sour(Max, True)"):
    return f"Facts:\n{fact}\n\nRules:\n{rule}($x, True) >>> Sour($x, True)\n\nQuery:\n{query}"


@pytest.mark.parametrize("fact, rule, predicted", [
    ("Wumpus(Max, True)", "Wumpus", "A"),           # Wumpus(max), Wumpus ⊆ Sour ⊢ Sour(max)
    ("Wumpus(Max, True)", "wumpus", None),          # another predicate: nothing follows
    ("wumpus(Max, True)", "Wumpus", None),
    ("wumpus(Max, True)", "wumpus", "A"),
    ("Is_A(Max, True)", "IsA", None),
    ("Wumpus(max, True)", "Wumpus", None),          # max is another individual than Max
])
def test_prontoqa_keeps_the_names_of_a_program_apart(fact, rule, predicted):
    row = example(raw_logic_programs=(program(fact, rule),))
    assert prontoqa.solve_example(row)["predicted"] == predicted


def test_a_legal_name_of_a_program_keeps_its_spelling():
    premises, query, _ = prontoqa.parse_logic_program(
        program("wumpus(Max, True)\nWumpus(max, True)", "Wumpus"))
    assert [p.to_unicode_str() for p in premises] == [
        "Wumpus2(max2)", "Wumpus(max)", "∀x (Wumpus(x) → Sour(x))"]
    assert query.to_unicode_str() == "Sour(max2)"


def theory(*triples, question):
    return {"id": "t", "theory": "", "rules": {},
            "triples": {f"triple{i}": {"text": "", "representation": r}
                        for i, r in enumerate(triples, 1)},
            "questions": {f"Q{i}": {"question": "", "answer": "?", "representation": r}
                          for i, r in enumerate(question, 1)}}


def test_proofwriter_keeps_the_words_of_a_theory_apart(tmp_path):
    bob, other = '("Bob" "is" "big" "+")', '("bob" "is" "big" "+")'
    path = write(tmp_path, theory(bob, question=[bob, other, '("Zoe" "is" "big" "+")',
                                                 '("zoe" "is" "big" "+")']))
    loaded = list(load_proofwriter_structured(path))
    assert [e.fol_conclusion for e in loaded] == ["Big(bob)", None, "Big(zoe)", "Big(zoe)"]
    assert "injective" in loaded[1].meta["fol_conversion_error"]
    # each question is an example of its own: Zoe in one and zoe in another do not meet


@pytest.mark.parametrize("one, other", [("bald eagle", "bald-eagle"), ("bald eagle", "baldEagle")])
def test_proofwriter_refuses_two_words_of_one_spelling(tmp_path, one, other):
    path = write(tmp_path, theory(f'("{one}" "is" "big" "+")', f'("{other}" "is" "red" "+")',
                                  question=[f'("{one}" "is" "red" "+")']))
    (loaded,) = load_proofwriter_structured(path)
    assert loaded.fol_premises == () and "injective" in loaded.meta["fol_conversion_error"]


# ---------------------------------------------------------------------------
# What is a legal name is asked of the grammar
# ---------------------------------------------------------------------------

def test_a_name_the_grammar_reads_is_not_renamed(tmp_path):
    plain = "∀x (Café(x) → In(x, new_york))"
    mixed = "∀x (Café(x) → In(x, new_york) ∨ Old(x) ∧ Tiny(x))"
    first, second = load_willow(write(
        tmp_path, {"NL_sentence": "", "FOL_expression": plain},
        {"NL_sentence": "", "FOL_expression": mixed}))
    assert first.fol_conclusion == plain
    assert second.fol_conclusion == "∀x (Café(x) → In(x, new_york) ∨ (Old(x) ∧ Tiny(x)))"
    assert second.meta["fol_name_mapping"] == {"predicates": {}, "terms": {}}
    # The second follows from the first by ∨-introduction, which it does only with the same names.
    premise, goal = (e.parse_conclusion().formula for e in (first, second))
    assert api.prove(goal, [premise]).status == "proved"


def test_the_other_adapters_ask_the_grammar_too():
    nodes, mapping = convert_proverqa_formulas(["Lives_in(Tom, new_york)"])
    assert nodes[0].to_unicode_str() == "Lives_in(tom, new_york)"
    assert mapping == {"predicates": {}, "constants": {"Tom": "tom"}}
    premises, _, _ = prontoqa.parse_logic_program(program("Is_A(new_york, True)", "Is_A"))
    assert premises[0].to_unicode_str() == "Is_A(new_york)"


# ---------------------------------------------------------------------------
# First-order gold is first-order
# ---------------------------------------------------------------------------

def test_a_capitalised_constant_is_repaired_in_every_row(tmp_path):
    rows = ["∀x (Student(x) → Likes(x, John))",
            "∀x (Student(x) → Likes(x, John) ∨ Old(x) ∧ Tiny(x))", "Loves(John, mary)"]
    loaded = list(load_willow(write(tmp_path, *[{"NL_sentence": "", "FOL_expression": r} for r in rows])))
    assert [e.fol_conclusion for e in loaded] == [
        "∀x (Student(x) → Likes(x, john))",
        "∀x (Student(x) → Likes(x, john) ∨ (Old(x) ∧ Tiny(x)))", "Loves(john, mary)"]
    assert all(e.meta["fol_name_mapping"]["terms"] == {"John": "john"} for e in loaded)


@pytest.mark.parametrize("premise", ["Cat(Tom)", "∀P (P(tom) → P(tom))", "□Cat(tom)", "K_a Cat(tom)"])
def test_the_audit_reports_gold_that_is_not_first_order(premise):
    (report,) = audit_examples([example([premise], "Cat(tom)")])
    assert report["all_parsed"] and not report["ok"] and not report["all_checked"]
    defect = report["defects"][0]
    assert (defect["kind"], defect["field"], defect["index"]) == ("not_first_order", "premises", 0)


def test_the_audit_accepts_first_order_gold():
    (report,) = audit_examples([example(
        ["∀x (Cat(x) → Purr(x))", "∃≥2 x Cat(x)", "|{x : Cat(x)}| ≥ 2", "∀x:Cat (Purr(x) ⊕ Sleep(x))",
         "Cat('Tom')", "Age(tom) ∨ ⊥"], "Purr(tom)")])
    assert report["ok"] and report["defects"] == []


CAT = {"Tom is a cat.": "Cat(Tom)", "All cats purr.": "∀x (Cat(x) → Purr(x))", "Tom purrs.": "Purr(Tom)"}


def test_the_solvers_refuse_a_translation_with_a_predicate_for_a_constant():
    row = DatasetExample("e", ("Tom is a cat.", "All cats purr."), (), "Tom purrs.", None, "yes", False,
                         {"task": "BQA", "logic_type": "first_order_logic"})
    for solver in (fracas.solve_example, logicbench.solve_example):
        with pytest.raises(ValueError, match="'Tom' stands in argument position"):
            solver(row, translate=CAT.get)
        fixed = {nl: fol.replace("Tom", "tom") for nl, fol in CAT.items()}
        assert solver(row, translate=fixed.get)["predicted"] == "yes"
    with pytest.raises(ValueError, match="'Tom' stands in argument position"):
        proverqa.solve_example(example(["Cat(Tom)"], "Cat(Tom)"))


def test_a_modal_translation_of_fracas_is_still_decided():
    row = DatasetExample("e", ("a",), (), "b", None, "yes", False, {})
    result = fracas.solve_example(row, translate={"a": "□(P ∧ Q)", "b": "□P"}.get)
    assert result["predicted"] == "yes"             # □ is monotone


def test_the_chemical_scorer_refuses_it_by_name():
    pytest.importorskip("rdkit")
    from unicode_logic_kit.eval.datasets import score_definition
    with pytest.raises(ValueError, match="no first-order formula"):
        score_definition("∀P (P(a) → P(a))", ["C"], [], dialect="unicode")


# ---------------------------------------------------------------------------
# A placeholder is bound
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("representation, formula", [
    ('("something" "is" "white" "+")', "∃x White(x)"),
    ('("something" "is" "white" "-")', "∃x ¬White(x)"),
    ('("Anne" "chases" "someone" "+")', "∃x Chases(anne, x)"),
    ('("something" "chases" "someone" "+")', "∃x ∃y Chases(x, y)"),
    ('("something" "chases" "something" "+")', "∃x ∃y Chases(x, y)"),
    ('("Anne" "is" "white" "+")', "White(anne)"),
    # in a rule the placeholder is one variable of the whole rule
    ('((("something" "is" "young" "+")) -> ("something" "is" "white" "+"))', "∀x (Young(x) → White(x))"),
    ('((("something" "chases" "something" "+")) -> ("something" "is" "white" "+"))',
     "∀x (Chases(x, x) → White(x))"),
])
def test_a_representation_is_a_closed_formula(representation, formula):
    node = parse_proofwriter_representation(representation)
    assert node.to_unicode_str() == formula
    assert api.check(node).is_closed


def test_a_question_about_something_is_answered(tmp_path):
    # White(anne) is a witness. Nothing says that somebody is not white: unknown in the open world,
    # and false in the closed one, whose only individual is anne.
    path = write(tmp_path, theory('("Anne" "is" "white" "+")', question=[
        '("something" "is" "white" "+")', '("something" "is" "white" "-")']))
    positive, negative = load_proofwriter_structured(path)
    assert solve_structured_example(positive)["predicted"] == "True"
    assert solve_structured_example(positive, semantics="cwa")["predicted"] == "True"
    assert solve_structured_example(negative)["predicted"] == "Unknown"
    assert solve_structured_example(negative, semantics="cwa")["predicted"] == "False"


# ---------------------------------------------------------------------------
# A list field is a list of strings
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("loader, record, field", [
    (load_c3po, {"id": "C:1", "all_positive_examples": "CCO"}, "all_positive_examples"),
    (load_c3po, {"id": "C:1", "parents": "CHEBI:1"}, "parents"),
    (load_c3po, {"id": "C:1", "xrefs": "x"}, "xrefs"),
    (load_folio, {"premises": "All cats purr.\nTom is a cat."}, "premises"),
    (load_folio, {"premises": ["a"], "premises-FOL": "Cat(tom)"}, "premises-FOL"),
    (load_folio, {"premises": ["a", "b"], "premises-FOL": ["Cat(tom)", None]}, "premises-FOL"),
    (load_logicnli, {"premises_nl": "Eli is not soft.", "hypothesis_nl": "h"}, "premises_nl"),
    (load_prontoqa, {"id": "p", "options": "A) True"}, "options"),
    (load_prontoqa, {"id": "p", "raw_logic_programs": "Facts:"}, "raw_logic_programs"),
])
def test_a_string_in_a_list_field_is_refused_by_name(tmp_path, loader, record, field):
    path = write(tmp_path, {}, record)
    with pytest.raises(ValueError, match=f"line 1: field '{field}' must be a list of strings"):
        list(loader(path))


def test_an_absent_or_null_list_is_empty(tmp_path):
    (first, second) = load_folio(write(tmp_path, {}, {"premises": None, "premises-FOL": []}))
    assert first.nl_premises == second.nl_premises == first.fol_premises == second.fol_premises == ()


# ---------------------------------------------------------------------------
# An example is audited as one
# ---------------------------------------------------------------------------

def defects(*args, **kwargs):
    return audit_examples([example(*args, **kwargs)])[0]["defects"]


def test_the_audit_compares_premises_with_sentences():
    assert defects(["Cat(tom)"], "Purr(tom)", nl=["Tom is a cat.", "All cats purr."]) == [
        {"kind": "premise_count_mismatch", "field": "example", "index": None,
         "detail": {"nl_premises": 2, "fol_premises": 1}}]
    # An adapter without formulas for its premises has nothing to pair.
    assert defects([], "Purr(tom)", nl=["Tom is a cat."]) == []


def test_the_audit_compares_the_formulas_with_each_other():
    assert defects(["Cook(tom)"], "∃x Cook(tom, x)") == [
        {"kind": "arity_conflict", "field": "example", "index": None,
         "detail": [{"namespace": "pred", "symbol": "Cook", "arities": [1, 2]}]}]
    assert defects(["P(f(tom))"], "P(f(tom, tom))")[0]["detail"] == [
        {"namespace": "func", "symbol": "f", "arities": [1, 2]}]
    # A conflict inside one formula is reported there, once.
    assert [(d["kind"], d["field"]) for d in defects(["Cook(tom) ∧ Cook(tom, tom)"], "Cook(tom)")] == [
        ("arity_conflict", "premises")]
    # Two spellings are two predicates, and nothing is wrong with either.
    assert defects(["Resolves_conflict(tom)"], "Resolves_conflicts(tom)") == []


# ---------------------------------------------------------------------------
# Small readers
# ---------------------------------------------------------------------------

def test_a_parallel_corpus_is_walked_in_every_language(tmp_path):
    for lang in ("de", "en"):
        folder = tmp_path / "data" / lang / "gold" / "p00" / "d0001"
        folder.mkdir(parents=True)
        (folder / f"{lang}.drs.sbn").write_text("dog.n.01\nbark.v.01 Agent -1", encoding="utf-8")
    loaded = list(load_pmb(tmp_path, known_bad_ids=frozenset({"p00/d0001/en"})))
    assert [(e.id, e.meta["lang"], e.known_bad) for e in loaded] == [
        ("p00/d0001/de", "de", False), ("p00/d0001/en", "en", True)]
    assert all(e.known_bad for e in load_pmb(tmp_path, known_bad_ids=frozenset({"p00/d0001"})))
    # One language: the identifier PMB itself uses.
    (only,) = load_pmb(tmp_path / "data" / "en")
    assert only.id == "p00/d0001"
    file = tmp_path / "data" / "en" / "gold" / "p00" / "d0001" / "en.drs.sbn"
    with pytest.raises(ValueError, match="duplicate document id"):
        list(load_pmb([file, file]))


@pytest.mark.parametrize("reader, name", [(pfolio._read_folio, "FOLIO.csv"),
                                          (lambda path: list(pfolio._iter_pfolio_blocks(path)), "P-FOLIO.csv")])
@pytest.mark.parametrize("content", ["", "a,b\n1,2\n"])
def test_a_csv_file_without_the_header_is_refused_by_name(tmp_path, reader, name, content):
    path = tmp_path / name
    path.write_text(content, encoding="utf-8")
    with pytest.raises(ValueError, match=f"is this {name}"):
        reader(path)


ANNE, BOB = "Anne is smart.", "Bob is big."


@pytest.mark.parametrize("text, proofs", [
    (f"@0: {ANNE}[(triple1)] @0: {BOB}[(triple2)]",
     {0: {ANNE: Leaf("triple1"), BOB: Leaf("triple2")}}),
    (f"@0: {ANNE}[(triple1)] {ANNE}[(triple3)]",
     {0: {ANNE: Or((Leaf("triple1"), Leaf("triple3")))}}),
    (f"@0: {ANNE}[(triple1 OR triple2)] @1: {BOB}[(triple2)] @0: {ANNE}[(triple2 OR triple3)]",
     {0: {ANNE: Or((Leaf("triple1"), Leaf("triple2"), Leaf("triple3")))}, 1: {BOB: Leaf("triple2")}}),
    (f"@0: {ANNE}[(triple1)] {ANNE}[(triple1)]", {0: {ANNE: Leaf("triple1")}}),
])
def test_no_derivation_is_dropped(text, proofs):
    assert parse_all_proofs(text) == proofs


@pytest.mark.parametrize("text", [f"{BOB}[(triple9)] @0: {ANNE}[(triple1)]", f"@0: {ANNE}[(triple1)] junk"])
def test_foreign_material_is_refused_wherever_it_stands(text):
    with pytest.raises(ValueError, match="unrecognised"):
        parse_all_proofs(text)


def test_the_documented_cache_key_is_the_one_that_is_read():
    pytest.importorskip("rdkit")
    from unicode_logic_kit.chem import mol_to_structure
    from unicode_logic_kit.eval.datasets import score_definition
    key = ("CCO", "chemlog", True, True)
    cache = {key: mol_to_structure("CCO")}
    score_definition("?[X]: o(X)", ["CCO"], [], structure_cache=cache)
    assert list(cache) == [key]


# --- an option no molecule can answer for ---------------------------------------------------------


@pytest.mark.parametrize("naming", ["papr", "ChemLog", "", None])
@pytest.mark.parametrize("smiles", ["CCO", "no molecule"])
def test_an_unknown_naming_is_the_callers_error_and_no_property_of_a_molecule(naming, smiles):
    # Two schemes exist, "chemlog" and "paper". The option is refused before the molecule is looked
    # at, so a wrong one is no cached build error, whatever the text of the molecule.
    pytest.importorskip("rdkit")
    from unicode_logic_kit.eval.datasets.c3po import _structure_for
    cache = {}
    with pytest.raises(ValueError, match="naming"):
        _structure_for(smiles, cache, naming=naming, aromatic=True, computed=True)
    assert cache == {}


def test_a_molecule_that_cannot_be_built_is_still_an_error_of_that_molecule():
    pytest.importorskip("rdkit")
    from unicode_logic_kit.chem.cache import StructureBuildError
    from unicode_logic_kit.eval.datasets.c3po import _structure_for
    cache = {}
    for naming in ("chemlog", "paper"):
        built = _structure_for("no molecule", cache, naming=naming, aromatic=True, computed=True)
        assert isinstance(built, StructureBuildError)
    assert len(cache) == 2
