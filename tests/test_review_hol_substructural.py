r"""Every step of a replay theory is an instance of the rule it names.

``by (rule R)`` unifies the statement with the conclusion of ``R`` and the chained facts with its
premises, and computes nothing: ``[A] @ []`` is ``append (Cons A Nil) Nil`` and no instance of the list
``[A]``, although ``simp`` proves the two equal. This module reads an emitted theory back (the
intro rules, the statements, the facts and the method of each step) and checks each step by matching
terms, so it needs no Isabelle. A ``simp`` step has to say the same sequent after the lists are computed.
"""

import re

import pytest

from unicode_logic_kit import MSFLParser
from unicode_logic_kit.fol.nodes import Atom, Constant, Number, Product, Tensor
from unicode_logic_kit.atp.linear import ILLDerivation, ILLSequent
from unicode_logic_kit.hol import to_isabelle_ill, to_isabelle_lambek
from unicode_logic_kit.hol.isabelle_substructural import (
    _ILL_INTROS, _LAMBEK_INTROS, ill_derivation_theory,
)

TOKEN = re.compile(r"''[^']*''|\\<\w+>|[A-Za-z]\w*|[()\[\],@#]|\S")


class Reader:
    """Terms as tuples: ``[A, B]`` and ``A # B # []`` are both ``cons A (cons B nil)``, which is what they
    are in HOL, and ``@`` is the function ``append``."""

    def __init__(self, text):
        self.tokens = TOKEN.findall(text)

    def peek(self):
        return self.tokens[0] if self.tokens else None

    def take(self, expected=None):
        token = self.tokens.pop(0)
        assert expected in (None, token), (expected, token)
        return token

    def expression(self):
        left = self.application()
        if self.peek() in ("@", "#"):
            operator = {"@": "append", "#": "cons"}[self.take()]
            left = (operator, left, self.expression())
        if self.peek() == r"\<noteq>":
            self.take()
            left = ("noteq", left, self.expression())
        return left

    def application(self):
        head, arguments = self.atom(), []
        while self.peek() not in (None, ")", "]", ",", "@", "#", r"\<noteq>"):
            arguments.append(self.atom())
        return (head, *arguments) if arguments else head

    def atom(self):
        token = self.take()
        if token == "(":
            inner = self.expression()
            self.take(")")
            return inner
        if token == "[":
            items = []
            while self.peek() != "]":
                items.append(self.expression())
                if self.peek() == ",":
                    self.take()
            self.take("]")
            result = "nil"
            for item in reversed(items):
                result = ("cons", item, result)
            return result
        return token


def read(text):
    reader = Reader(text)
    term = reader.expression()
    assert reader.tokens == [], text
    return term


VARIABLE = re.compile(r"[ABCDG]\d?")


def match(pattern, term, binding):
    """Whether ``term`` is ``pattern`` with the bindings so far, extended (first-order matching)."""
    if isinstance(pattern, str):
        if VARIABLE.fullmatch(pattern):
            return binding.setdefault(pattern, term) == term
        return pattern == term
    return (isinstance(term, tuple) and len(pattern) == len(term)
            and all(match(p, t, binding) for p, t in zip(pattern, term)))


def elements(term):
    """The list a list term computes to."""
    if term == "nil":
        return []
    if term[0] == "cons":
        return [term[1], *elements(term[2])]
    if term[0] == "append":
        return elements(term[1]) + elements(term[2])
    assert term[:2] == ("map", "IBang"), term
    return [("IBang", element) for element in elements(term[2])]


def value(term):
    """A statement with its lists computed."""
    if term[0] == "noteq":
        return bool(elements(term[1])) or "false"
    assert term[0] == "derivable"
    return elements(term[1]), term[2]


STEP = re.compile(r'have (\w+): "([^"]*)"\s*(?:using ([\w ]+?) )?by (?:\(rule (\w+)\)|simp)')


def rules_of_a_checked_replay(theory, intros):
    """Check every step of ``theory``; return the names of the intro rules it uses."""
    schemas = {}
    for name, body in intros:
        assert f'{name}: "{body}"' in theory           # the theory states the rule the check uses
        *premises, conclusion = [read(part) for part in body.split(r"\<Longrightarrow>")]
        schemas[name] = premises, conclusion
    facts, used = {}, set()
    for name, statement, using, rule in STEP.findall(theory):
        term, chained = read(statement), [facts[fact] for fact in using.split()]
        if rule:
            premises, conclusion = schemas[rule]
            binding = {}
            assert len(chained) == len(premises), (name, rule)
            assert (all(match(p, t, binding) for p, t in zip(premises, chained))
                    and match(conclusion, term, binding)), f"{name} is no instance of {rule}: {statement}"
            used.add(rule)
        elif chained:
            assert [value(term)] == [value(fact) for fact in chained], name
        else:
            assert value(term) is True, name
        facts[name] = term
    lemma = re.search(r'lemma \w+: "([^"]*)"', theory).group(1)
    last = re.search(r"show \?thesis using (\w+) by simp", theory).group(1)
    assert value(facts[last]) == value(read(lemma))
    assert len(facts) == theory.count("  have ")
    return used


ILL = MSFLParser(linear=True)
LAMBEK = MSFLParser(lambek=True)

# Each sequent is derivable; the rule it is there for, or what is special about it, is next to it.
ILL_SEQUENTS = [
    ([], "A ⊸ A"),                             # ⊸R with nothing left in the context
    (["B"], "A ⊸ (B ⊗ A)"),                    # ⊸R with a rest
    (["A ⊸ (B ⊸ C)"], "B ⊸ (A ⊸ C)"),          # ⊸R twice, ⊸L twice
    (["P", "P ⊸ P"], "P"),                     # ⊸L: the B of A ⊸ B is also in the other context
    (["Q", "Q ⊸ Q", "Q ⊸ R"], "R"),
    (["A", "A ⊸ B", "B ⊸ B"], "B"),
    (["A", "B", "B ⊸ A", "A ⊸ B"], "A ⊗ B"),   # and with the two implications crossed
    (["𝟙", "A"], "A"), ([], "𝟙"),              # 1L, 1R
    (["A ⊗ B"], "B ⊗ A"),                      # ⊗L, ⊗R, exchange
    (["A ⊗ A", "A"], "A ⊗ (A ⊗ A)"),           # ⊗L with the same formula next to it
    (["A & B"], "B & A"),                      # &L1, &L2, &R
    (["A ⊕ B"], "B ⊕ A"),                      # ⊕L, ⊕R1, ⊕R2
    (["!A"], "!(A ⊗ A)"),                      # !C, !D, !P
    (["!A", "B"], "B"),                        # !W
    (["A"], "⊤"),                              # ⊤R
    (["A", "𝟘"], "B ⊕ C"),                     # 0L
    (["A ⊕ 𝟘"], "A ⊕ B"),                      # 0L (or ⊕R) below ⊕L
    (["𝟘", "B"], "C ⊸ D"),
]


@pytest.mark.parametrize("premises, goal", ILL_SEQUENTS, ids=lambda v: v if isinstance(v, str) else ",".join(v))
def test_every_step_of_a_linear_replay_is_an_instance_of_its_rule(premises, goal):
    theory = to_isabelle_ill([ILL.parse(p) for p in premises], ILL.parse(goal))
    assert rules_of_a_checked_replay(theory, _ILL_INTROS)


def test_the_linear_sequents_use_every_rule():
    used = set()
    for premises, goal in ILL_SEQUENTS:
        theory = to_isabelle_ill([ILL.parse(p) for p in premises], ILL.parse(goal))
        used |= rules_of_a_checked_replay(theory, _ILL_INTROS)
    assert used == {name for name, _ in _ILL_INTROS}


def test_the_fact_of_an_axiom_rule_has_the_plain_list_the_next_rule_reads():
    # 𝟘 ⊢ A & B by &R from two instances of 0L. The proof search ends at 0L at once, so the
    # derivation is given: ZeroL states "[] @ [IZero]", and WithR has one G in both premises and below.
    zero, both = ILL.parse("𝟘"), ILL.parse("A & B")
    leaves = tuple(ILLDerivation(ILLSequent((zero,), side), "0L") for side in (both.left, both.right))
    theory = ill_derivation_theory(ILLDerivation(ILLSequent((zero,), both), "&R", leaves))
    assert rules_of_a_checked_replay(theory, _ILL_INTROS) == {"ZeroL", "WithR"}


LAMBEK_SEQUENTS = [
    (["B"], "A \\ (A • B)"),                   # \R: A, B ⊢ A • B
    (["A \\ B", "B \\ C"], "A \\ C"),          # \R, \L twice
    (["A"], "(B / A) \\ B"),                   # \R, /L (lifting from the left)
    (["A"], "B / (A \\ B)"),                   # /R, \L
    (["A / B", "B / C"], "A / C"),
    (["A • (B • C)"], "(A • B) • C"),          # •L, •R
]


@pytest.mark.parametrize("sequence, goal", LAMBEK_SEQUENTS, ids=lambda v: v if isinstance(v, str) else ",".join(v))
def test_every_step_of_a_lambek_replay_is_an_instance_of_its_rule(sequence, goal):
    theory = to_isabelle_lambek([LAMBEK.parse(s) for s in sequence], LAMBEK.parse(goal))
    assert rules_of_a_checked_replay(theory, _LAMBEK_INTROS)


def test_the_lambek_sequents_use_every_rule():
    used = set()
    for sequence, goal in LAMBEK_SEQUENTS:
        theory = to_isabelle_lambek([LAMBEK.parse(s) for s in sequence], LAMBEK.parse(goal))
        used |= rules_of_a_checked_replay(theory, _LAMBEK_INTROS)
    assert used == {name for name, _ in _LAMBEK_INTROS}


def test_the_check_itself_tells_a_wrong_shape():
    # ([A] @ []) is no instance of G in "derivable (G @ [A]) B ⟹ derivable G (ILImp A B)" once the
    # fact has bound G to []
    schema = read("derivable G (ILImp A B)")
    binding = {}
    assert match(read("derivable (G @ [A]) B"), read("derivable ([] @ [p]) p"), binding)
    assert match(schema, read("derivable [] (ILImp p p)"), dict(binding))
    assert not match(schema, read("derivable ([] @ []) (ILImp p p)"), dict(binding))


@pytest.mark.parametrize("export, both", [(to_isabelle_ill, Tensor), (to_isabelle_lambek, Product)])
def test_two_atoms_that_print_alike_are_refused(export, both):
    # P(1) with the numeral and P(1) with a constant named 1 are two atoms and would be one string
    pair = both(Atom("P", (Number(1),)), Atom("P", (Constant("1"),)))
    with pytest.raises(NotImplementedError, match="two different atoms have one key"):
        export([pair], pair)
