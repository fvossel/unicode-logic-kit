"""No name in a theory the kit writes is a word of Isabelle's syntax.

``consts open :: …`` does not parse (``open`` is a keyword of the outer syntax), ``consts
ML_file :: "i"`` reads as the command ``ML_file`` with the file ``i``, and ``∀o. …`` does not
parse either (``o`` is a delimiter of HOL's inner syntax, function composition). Every Isabelle
writer keeps the names it derives from a formula off
:data:`~unicode_logic_kit.hol._isabelle_words.ISABELLE_WORDS` (read off Isabelle by
``tools/isabelle_words.py``): a symbol whose name is a word gets the next numbered variant
(``open`` → ``open_2``), an intuitionistic atom the ``p_`` prefix (``open`` → ``p_open``).

The live tests build, for every writer, a theory whose predicates, constants and bound
variables are all 368 words, and regenerate the word list from the local Isabelle.
"""

import os
import re
import subprocess
import sys
import types
import uuid

import pytest

from unicode_logic_kit.fol.nodes import (
    And, Atom, Constant, Implies, Not, Or, Quantifier, Variable, Would,
)
from unicode_logic_kit.fol._msfl_nodes import SortedQuantifier
from unicode_logic_kit.hol import (
    classical, free, ho_modal, intuitionistic, isabelle_modal, manyvalued, secondorder,
    thirdorder,
)
from unicode_logic_kit.hol._isabelle_words import ISABELLE_WORDS
from unicode_logic_kit.hol.isabelle_runner import check_theory, isabelle_available

WORDS = sorted(ISABELLE_WORDS)
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def test_the_word_list_holds_the_words_that_broke_theories():
    assert len(ISABELLE_WORDS) == 368
    # outer keywords (a command, minor keywords) and inner delimiters
    assert {"ML_file", "lemma", "open", "where", "fixes", "in", "is", "for"} <= ISABELLE_WORDS
    assert {"o", "O", "if", "then", "else", "of", "case", "let", "THE", "SOME"} <= ISABELLE_WORDS
    assert all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", word) for word in ISABELLE_WORDS)
    # ordinary names stay free
    assert not {"P", "Q", "socrates", "open_2", "in_2", "p_open", "Rain"} & ISABELLE_WORDS


# ---------------------------------------------------------------------------
# One formula, every first-order writer: ∀o (open(o) → open('in'))
# ---------------------------------------------------------------------------

_O = Variable("o")
_SMALL = Quantifier("∀", _O, Implies(Atom("open", (_O,)), Atom("open", (Constant("in"),))))

_WRITERS = {
    "to_isabelle_fol": lambda f: classical.to_isabelle_fol(f, theory_name="T"),
    "isabelle_modal_theory": lambda f: isabelle_modal.isabelle_modal_theory(
        f, tactic="oops", theory_name="T"),
    "to_isabelle_ho_modal": lambda f: ho_modal.to_isabelle_ho_modal(f, name="T", proof="oops"),
    "to_isabelle_so": lambda f: secondorder.to_isabelle_so(f, name="T"),
    "to_isabelle_to": lambda f: thirdorder.to_isabelle_to(f, name="T", proof="oops"),
    "to_isabelle_free": lambda f: free.to_isabelle_free(f, theory_name="T"),
}


def _declared(text):
    return re.findall(r"^\s*consts\s+([A-Za-z][A-Za-z0-9_']*)", text, re.M)


@pytest.mark.parametrize("writer", sorted(_WRITERS))
def test_a_symbol_named_like_a_word_gets_the_next_name(writer):
    text = _WRITERS[writer](_SMALL)
    declared = _declared(text)
    assert "open_2" in declared and "in_2" in declared
    assert "open" not in declared and "in" not in declared
    # the bound variable o is printed o_2: binders and constants share the pool
    assert re.search(r"\bo_2\b", text) and not re.search(r"(\\<forall>|\\<lambda>)\s*o\b", text)


@pytest.mark.parametrize("writer", sorted(_WRITERS))
def test_no_declared_name_is_a_word_even_when_every_symbol_is_one(writer):
    parts = []
    for p, c, v in zip(WORDS[0::3], WORDS[1::3], WORDS[2::3]):
        x = Variable(v)
        parts.append(Quantifier("∀", x, Implies(Atom(p, (x,)), Atom(p, (Constant(c),)))))
    formula = parts[0]
    for part in parts[1:]:
        formula = And(formula, part)
    declared = _declared(_WRITERS[writer](formula))
    assert len(declared) >= 2 * len(parts)
    assert not set(declared) & ISABELLE_WORDS


def test_intuitionistic_atoms_are_named_together():
    names = intuitionistic._isa_atom_names(["r", "p_r", "open", "p_open", "⊥", "Rain"])
    assert names == {"r": "p_r", "p_r": "p_r_2", "open": "p_open", "p_open": "p_open_2",
                     "⊥": "bottom", "Rain": "Rain"}
    text = intuitionistic.to_isabelle_intuitionistic(Or(Atom("open", ()), Not(Atom("open", ()))),
                                                     theory_name="T")
    assert 'consts p_open :: "\\<sigma>"' in text


def test_a_default_matrix_value_name_is_not_a_word():
    # a value "hen" would be called "then", a delimiter of the inner syntax
    matrix = types.SimpleNamespace(values=("hen", "x"), name="m")
    assert manyvalued._resolve_value_names(matrix, None) == {"hen": "then_1", "x": "tx"}


# ---------------------------------------------------------------------------
# Live: every writer's theory loads with every word as a symbol
# ---------------------------------------------------------------------------

def _conj(nodes):
    if len(nodes) == 1:
        return nodes[0]
    middle = len(nodes) // 2
    return And(_conj(nodes[:middle]), _conj(nodes[middle:]))


def _first_order():
    return _conj([Quantifier("∀", Variable(v), Implies(Atom(p, (Variable(v),)),
                                                       Or(Atom(p, (Constant(c),)),
                                                          Not(Atom(p, (Constant(c),))))))
                  for p, c, v in zip(WORDS[0::3], WORDS[1::3], WORDS[2::3])])


def _tensor(nodes, Tensor):
    out = nodes[0]
    for node in nodes[1:]:
        out = Tensor(out, node)
    return out


def _propositional(words):
    return _conj([Or(Atom(w, ()), Not(Atom(w, ()))) for w in words])


#: For the writers that enumerate every valuation (3**n): a command, minor keywords, delimiters.
_FEW = ["ML_file", "open", "o", "O", "if", "THE", "lemma", "in"]


def _live_writers():
    from unicode_logic_kit.fol._linear_nodes import Tensor
    from unicode_logic_kit.hol import isabelle_conditional, isabelle_relevant, isabelle_substructural
    from unicode_logic_kit.hol.deepshallow import intuitionistic as ds_int
    from unicode_logic_kit.hol.deepshallow import modal as ds_modal
    from unicode_logic_kit.hol.deepshallow import qml as ds_qml
    from unicode_logic_kit.hol.deepshallow import relevant as ds_rel

    name = lambda: "W" + uuid.uuid4().hex[:8]  # noqa: E731
    fo, prop = _first_order(), _propositional(WORDS)
    return {
        "to_isabelle_fol": lambda: classical.to_isabelle_fol(fo, theory_name=name()),
        "to_isabelle_msfol": lambda: classical.to_isabelle_msfol(_conj([
            SortedQuantifier("∀", Variable(v), s, Implies(Atom(p, (Variable(v),)),
                                                          Atom(p, (Variable(v),))))
            for s, p, v in zip(WORDS[0::3], WORDS[1::3], WORDS[2::3])]), theory_name=name()),
        "isabelle_modal_theory": lambda: isabelle_modal.isabelle_modal_theory(
            fo, tactic="oops", theory_name=name()),
        "to_isabelle_ho_modal": lambda: ho_modal.to_isabelle_ho_modal(fo, name=name(),
                                                                      proof="oops"),
        "to_isabelle_so": lambda: secondorder.to_isabelle_so(fo, name=name()),
        "to_isabelle_to": lambda: thirdorder.to_isabelle_to(fo, name=name(), proof="oops"),
        "to_isabelle_free": lambda: free.to_isabelle_free(fo, theory_name=name()),
        "to_isabelle_intuitionistic": lambda: intuitionistic.to_isabelle_intuitionistic(
            prop, theory_name=name()),
        "to_isabelle_relevant": lambda: isabelle_relevant.to_isabelle_relevant(
            prop, theory_name=name(), proof="oops"),
        "to_isabelle_k3lp": lambda: manyvalued.to_isabelle_k3lp(_propositional(_FEW)),
        "isabelle_conditional_theory": lambda: isabelle_conditional.isabelle_conditional_theory(
            _conj([Would(Atom(a, ()), Atom(b, ())) for a, b in zip(WORDS[0::2], WORDS[1::2])]),
            theory_name=name(), proof="oops"),
        "to_isabelle_ill": lambda: isabelle_substructural.to_isabelle_ill(
            [Atom(w, ()) for w in _FEW], _tensor([Atom(w, ()) for w in _FEW], Tensor),
            theory_name=name()),
        "modal_faithfulness_theory": lambda: ds_modal.modal_faithfulness_theory(name(), prop),
        "intuitionistic_faithfulness_theory":
            lambda: ds_int.intuitionistic_faithfulness_theory(name(), prop),
        "relevant_faithfulness_theory":
            lambda: ds_rel.relevant_faithfulness_theory(name(), prop),
        "qml_deep_faithfulness_theory": lambda: ds_qml.qml_deep_faithfulness_theory(name(), fo),
    }


_LIVE = pytest.mark.skipif(
    not isabelle_available(),
    reason="no Isabelle installation found (set UFK_ISABELLE_HOME / ISABELLE_HOME)")


@pytest.mark.isabelle_live
@_LIVE
@pytest.mark.parametrize("writer", sorted(_live_writers()))
def test_the_theory_loads_with_every_word_as_a_symbol_live(writer):
    text = _live_writers()[writer]()
    theory = re.search(r"^\s*theory\s+(\S+)", text, re.M).group(1)
    result = check_theory(text, theory, session_timeout=240)
    assert result.ok, result.output[-2000:]


@pytest.mark.isabelle_live
@_LIVE
def test_the_word_list_is_what_the_local_isabelle_says_live():
    run = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "isabelle_words.py")],
                         capture_output=True, text=True, encoding="utf-8", timeout=900, cwd=ROOT)
    assert run.returncode == 0, run.stderr[-2000:]
    words = {line for line in run.stdout.splitlines()[1:] if line}
    assert words == ISABELLE_WORDS, (sorted(words - ISABELLE_WORDS),
                                     sorted(ISABELLE_WORDS - words))
