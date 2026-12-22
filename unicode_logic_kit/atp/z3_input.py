"""Z3 input/output: turn a Z3 expression (or an SMT-LIB2 string) into the AST,
and a toolkit :class:`Node` back into SMT-LIB2 text.

Two reverse (read) directions for the Z3 back-end:

- :func:`from_z3` — convert a ``z3.ExprRef`` into a toolkit :class:`Node` (the inverse
  of :meth:`Node.to_z3`).
- :func:`parse_smtlib` / :func:`load_smtlib` — parse an SMT-LIB2 string/file (via Z3's
  own parser) and convert every assertion with :func:`from_z3`.

And one forward (write) direction:

- :func:`to_smtlib` — the general inverse of :func:`parse_smtlib`: render a
  :class:`Node` (plus optional premises) as a standalone, sanitisation-correct
  SMT-LIB2 problem. See its own docstring for what "sanitisation-correct" buys
  over a naive ``to_z3()`` + ``z3.Solver.to_smt2()`` combination.

Lossiness (inherent to Z3): :meth:`Node.to_z3` maps :class:`Variable`, :class:`Constant`
and :class:`Number` all onto symbols of one uninterpreted sort ``S``. A *bound* variable
(a Z3 de-Bruijn ``Var`` node) comes back as a :class:`Variable`; a *free* symbol comes
back as a :class:`Constant`, except for the symbol ``x!v`` that ``to_z3`` writes for a
free :class:`Variable` ``x`` (see :class:`~unicode_logic_kit.fol.nodes.Z3Env`), which comes
back as that variable, and the symbol ``x!v!c`` or ``x!c!c`` it writes for a constant named
``x!v`` or ``x!c``, which comes back as that constant. A symbol is a :class:`Number` only
when its name IS the text a numeral is written as (ASCII digits, a minus sign, a point:
``5``, ``-3``, ``2.5``, ``1e-07``); ``inf``, ``nan``, ``+5`` and a name in other digits
are constants. The reading of a marked name is injective on the names of one text: a
bound or free ``x!v`` is read as the variable ``x`` unless ``x`` is itself a variable of the
text, and then as the variable ``x!v`` (a text that binds ``a!v`` and ``a`` binds two
variables); a symbol ``a!c`` that no writer produces is the constant ``a!c``, and the symbol
``a!c!c`` that the writer gives that constant is read as ``a!c`` unless the text holds
``a!c`` too, and then as ``a!c!c`` (a text with both holds two constants). A numeral is
the constant of its VALUE, so ``1.0`` and
``1`` come back as one :class:`Number`. The conversion is therefore **meaning-preserving**,
not necessarily structure-preserving.

**Operators.** Only a symbol the text declares is read as a symbol of the kit. An operator that
Z3 interprets is read by its meaning: ``A == B`` is :class:`Iff` when the operands are Boolean
and an ``=`` :class:`Atom` when they are individuals; ``distinct`` is the conjunction of the
pairwise ``≠`` (of the pairwise ``¬(A ↔ B)`` on Booleans); ``xor`` is :class:`Xor`; ``ite`` over
formulas is ``(C → A) ∧ (¬C → B)`` and ``ite`` over terms is split into the cases of the atom it
stands in (``abs`` with it); ``+`` and ``*`` of any number of terms are folded into the binary operators the kit
gives a meaning to; a quantifier over a Boolean is the conjunction (``∀``) or the disjunction
(``∃``) of its two instances; an empty conjunction is ``$true``, an empty disjunction ``$false``.
Every other interpreted operator (``div``, ``mod``, ``to_int``, a bit-vector, array, string or
datatype operator, a recursive definition, ...) has no counterpart in the kit and is refused by
name with a ``TypeError``; so is a Boolean in the place of a term (``(P true)``). ``div`` is NOT
``/``: the kit's ``/`` is the real division.

**Names.** Two symbols of a text are two names. A bound variable is renamed when its scope refers
to an outer variable of the same name (SMT-LIB's ``let`` and the Z3 API both build such
expressions), a symbol declared twice over different sorts gets a second name (``q``, ``q_2``), and
so does a declared symbol that is spelled like something the kit reads otherwise (a proposition
``$false``, a predicate ``=``, a symbol ``<`` in a text that has the arithmetic ``<`` too).

**Sorts.** One uninterpreted sort, or ``Int``, or ``Real``, is the one domain of the formulas read,
which carry no sorts. In a text over several sorts with a quantifier in it, a quantifier over a
declared sort is a :class:`~unicode_logic_kit.fol.nodes.SortedQuantifier`, and a constant of such a
sort a :class:`~unicode_logic_kit.fol.nodes.SortedConstant` (an arithmetic sort is the whole domain:
it is infinite, so the other sorts fit in it). Two texts have no such reading and are refused: one
that applies a function whose value lies in a quantified sort (nothing in a formula of the kit says
that ``f(x)`` is in the sort), and one that mixes integer variables or constants with real terms
(no formula of the kit says that a number is an integer). The reading of an ``Int`` text is meant for
``sort='int'`` of :mod:`~unicode_logic_kit.atp.z3_arith`; the default there is the reals.

This same lossiness applies to a :func:`to_smtlib` round trip: it goes through
``Node.to_z3``/``from_z3`` on the way back in, so it inherits exactly this table.

Public API: :func:`from_z3`, :func:`parse_smtlib`, :func:`load_smtlib`, :func:`to_smtlib`.
"""

import math
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

import z3

from ..fol.nodes import (
    Node, Variable, Constant, Number, Function,
    Atom, Not, And, Or, Xor, Implies, Iff,
)
from ..fol._fol_nodes import Quantifier, Z3Env, kit_name_of_z3_symbol, numeral_key
from ..fol._identifiers import fresh_variable_like
from ..fol._msfl_nodes import SortedConstant, SortedQuantifier
from ..fol._truth_constants import FALSE, TRUE, is_truth_constant


# Arithmetic relation kinds → toolkit predicate names.
_ARITH_PRED = {
    z3.Z3_OP_LT: "<", z3.Z3_OP_LE: "≤", z3.Z3_OP_GT: ">", z3.Z3_OP_GE: "≥",
}

# Arithmetic operator kinds → (toolkit function name, value of the operator on no terms). Each is
# binary in the kit, and a longer application is folded from the left, as ``1 + 2 + 3`` is parsed.
# ``div`` is not here: the kit has one ``/``, and it is the real division.
_ARITH_FUNC = {
    z3.Z3_OP_ADD: ("+", 0), z3.Z3_OP_MUL: ("*", 1), z3.Z3_OP_SUB: ("-", None), z3.Z3_OP_DIV: ("/", None),
}

# The names the kit gives a meaning to, as ``(role, name, arity)``. The first group has it on every
# route; the second is what the arithmetic routes interpret, so in a text that has arithmetic a
# declared symbol of such a name must not be read as the operator.
_ARITHMETIC_NAMES = frozenset(
    {("predicate", name, 2) for name in _ARITH_PRED.values()}
    | {("function", name, 2) for name, _ in _ARITH_FUNC.values()} | {("function", "-", 1)})

_ARITHMETIC_SORTS = (z3.Z3_INT_SORT, z3.Z3_REAL_SORT)
_READ_SORTS = _ARITHMETIC_SORTS + (z3.Z3_UNINTERPRETED_SORT, z3.Z3_BOOL_SORT)

# How many copies of a sub-formula the reader writes for the Booleans of a text: 2 to the number of
# quantified Booleans it stands under, and the number of cases the term-level ``ite`` of one atom make.
_MAX_CASES = 1024


def _fold(cls, parts, empty: Node) -> Node:
    """Right-fold a list of formulas into nested binary ``cls`` nodes; ``empty`` is the value for no formula."""
    if not parts:
        return empty
    result = parts[-1]
    for part in reversed(parts[:-1]):
        result = cls(part, result)
    return result


def _const_or_number(name: str) -> Node:
    """A 0-ary symbol of an uninterpreted sort: a :class:`Number` if its name is a numeral as the kit writes it, else Constant.

    A numeral is written as :func:`~unicode_logic_kit.fol._fol_nodes.numeral_key` of its value,
    so a symbol is read back as the number exactly when its name IS that text of a finite
    number: ASCII digits, a minus sign, a point, an exponent. Python's own ``int`` and
    ``float`` accept more (``inf``, ``nan``, ``+5``, ``1_000``, ``5.``, a number with
    spaces around it, digits of other scripts), and each of those is a CONSTANT of that
    name here: reading two of them as one number would merge distinct constants of the text.

    Only a symbol of an uninterpreted sort is read this way (the caller sees to it): that
    is where the kit's writer puts a numeral. A symbol of an arithmetic sort is a symbol
    whatever its name, because a text over ``Int`` or ``Real`` has numerals of its own:
    in ``(declare-fun |1| () Int) (assert (not (= |1| 1)))`` the symbol ``|1|`` and the
    numeral ``1`` are two terms (the text is satisfiable), and reading both as the number
    would make the assertion ``¬ 1 = 1``.
    """
    try:
        integer = int(name)
    except ValueError:
        pass
    else:
        return Number(integer) if numeral_key(integer) == name else Constant(name)
    try:
        real = float(name)
    except ValueError:
        return Constant(name)
    return Number(real) if math.isfinite(real) and numeral_key(real) == name else Constant(name)


def _numeral_of_rational(numerator: int, denominator: int) -> float:
    """The value of the Z3 numeral ``numerator / denominator`` (lowest terms) as a :class:`Number` holds it.

    That is an ``int`` for a whole numeral and a ``float`` for any other. A numeral is read exactly
    or refused, as a decimal text is
    (:func:`~unicode_logic_kit.fol._fol_nodes._numeral_from_text`): a whole value is the ``int``, and
    a fraction is the decimal text it spells, when it spells one (the denominator has no prime
    factor but 2 and 5), read by that same function, so ``1/10`` is ``0.1``, a decimal of more than
    15 significant digits is refused (Z3 reads ``0.30000000000000004`` and ``0.30000000000000005``
    as two different rationals, and one float is the nearest to both), and so is a fraction that
    has no decimal text (``1/3``: no float is that number, and the nearest one would be another
    numeral).

    Raises:
        ValueError: the numeral is not a whole number and has no decimal text of at most 15
            significant digits (see above).
    """
    from ..fol._fol_nodes import _numeral_from_text

    if denominator == 1:
        return numerator
    remaining, twos, fives = denominator, 0, 0
    while remaining % 2 == 0:
        remaining //= 2
        twos += 1
    while remaining % 5 == 0:
        remaining //= 5
        fives += 1
    if remaining != 1:
        raise ValueError(
            f"the numeral {numerator}/{denominator} has no decimal text (its denominator has a prime "
            f"factor other than 2 and 5), so no floating-point number is that numeral, and reading "
            f"the nearest one would make it another numeral than the one written. Keep it as the "
            f"quotient of two integers, or give a decimal with at most 15 significant digits "
            f"instead")
    places = max(twos, fives)
    scaled = str(abs(numerator) * 10 ** places // denominator).rjust(places + 1, "0")
    text = f"{'-' if numerator < 0 else ''}{scaled[:-places]}.{scaled[-places:]}"
    return _numeral_from_text(text)


def _constant_readings(names) -> Dict[str, str]:
    """The kit's name of each constant that a text holds under the Z3 names ``names``: two symbols, two names.

    The writer W (:func:`~unicode_logic_kit.fol._fol_nodes.z3_constant_name`) gives the constant ``n``
    the symbol ``n``, or ``n!c`` when ``n`` ends in a mark (``!v`` or ``!c``). Its inverse R
    (:func:`~unicode_logic_kit.fol._fol_nodes.kit_name_of_z3_symbol`) strips a ``!c`` that follows
    a mark and keeps every other name. R alone does not keep two symbols of a text that a writer did
    not write apart: ``a!c`` is no writer's symbol (the constant ``a`` is written ``a``) and R keeps
    it, while ``a!c!c`` is the symbol of the constant ``a!c`` and R gives that name too. So the
    symbols are read shortest first, each as R of it unless an earlier symbol has that reading
    already, and then as written: a text that holds both is read as two constants, ``a!c`` and
    ``a!c!c``; a symbol that no writer writes is read as itself, whatever else the text holds.
    """
    # (1) R(W(n)) = n for every name n, so R is injective on the image of W; (2) R(s) = s unless s = W(R(s)), so a symbol
    # outside the image is read as itself; (3) shortest first, s is read as R(s) or as s, and no earlier reading is s: an
    # earlier s' is no longer than s and R(s') = s needs s' = s or len(s') = len(s) + 2, so no two readings are equal.
    readings: Dict[str, str] = {}
    taken: Set[str] = set()
    for raw in sorted(names, key=lambda name: (len(name), name)):
        kit_name = kit_name_of_z3_symbol(raw)[0]
        if kit_name in taken:
            kit_name = raw
        taken.add(kit_name)
        readings[raw] = kit_name
    return readings


def _variable_name(name, taken: FrozenSet[str]) -> str:
    """The kit's name of a variable that Z3 holds as ``name`` (a bound name, or a free symbol ``x!v``).

    ``x!v`` is what :meth:`Node.to_z3` writes for the variable ``x``, so it is read back as ``x``
    -- unless ``x`` is itself the name of a variable of the text (``taken``, the ``variables`` of
    :func:`_text_names`): a text that binds ``a!v`` and ``a`` in one quantifier names TWO
    variables, and stripping the mark would make them one (``∀a ∀a (P(a, a) → Q)`` is a weaker
    sentence than ``∀a!v ∀a (P(a!v, a) → Q)``), or would let a bound ``a`` capture a free symbol
    ``a!v``. A name whose stripped form is taken is read as it is written. So the reading is
    injective on the names of one text: two names read alike only when they are one.
    """
    raw = str(name)
    kit_name, is_variable = kit_name_of_z3_symbol(raw)
    return kit_name if is_variable and kit_name not in taken else raw


def _is_bool(expr) -> bool:
    """True iff the Z3 expression has Boolean sort."""
    return expr.sort_kind() == z3.Z3_BOOL_SORT


def _is_uninterpreted(expr) -> bool:
    """True iff ``expr`` is the application of a symbol that the text declares."""
    return z3.is_app(expr) and expr.decl().kind() == z3.Z3_OP_UNINTERPRETED


def _signature(decl) -> Tuple[int, ...]:
    """The domain sorts and the range sort of a declaration, as ids: what tells two symbols of one name apart."""
    return tuple(decl.domain(i).get_id() for i in range(decl.arity())) + (decl.range().get_id(),)


class _TextReader:
    """Reads the Z3 expressions of ONE text (one expression, or every assertion of an SMT-LIB text).

    What a symbol of the text is called, and whether the formulas carry sorts, depends on the
    whole text, so the constructor walks over all the expressions once and :meth:`read` then
    converts each of them. The rules are those of the module docstring.
    """

    def __init__(self, exprs):
        self._exprs = list(exprs)      # keeps the terms, and with them the ids used as keys, alive
        self._free: Dict[int, FrozenSet[int]] = {}
        self._cases_open = 1
        self._survey()

    # --- the walk over the whole text ---------------------------------------------------------

    def _survey(self) -> None:
        """Collect the symbols, the bound names and the sorts of the text, then fix the names."""
        symbols: Dict[tuple, object] = {}        # (role, name, signature) -> declaration, in order of occurrence
        bound: Set[str] = set()
        sorts: Dict[int, object] = {}            # the declared sorts
        quantified: Set[int] = set()             # ... those a quantifier ranges over
        int_symbols = real_terms = arithmetic = binders = False
        seen: Set[int] = set()
        stack = list(reversed(self._exprs))
        while stack:
            node = stack.pop()
            if node.get_id() in seen:
                continue
            seen.add(node.get_id())
            if z3.is_quantifier(node):
                for i in range(node.num_vars()):
                    sort = node.var_sort(i)
                    if sort.kind() == z3.Z3_BOOL_SORT:
                        continue
                    binders = True
                    bound.add(str(node.var_name(i)))
                    int_symbols |= sort.kind() == z3.Z3_INT_SORT
                    if sort.kind() == z3.Z3_UNINTERPRETED_SORT:
                        quantified.add(sort.get_id())
                        sorts.setdefault(sort.get_id(), sort)
                    else:
                        arithmetic = True
                stack.append(node.body())
                continue
            kind = node.sort_kind()
            real_terms |= kind == z3.Z3_REAL_SORT
            arithmetic |= kind in _ARITHMETIC_SORTS
            if kind == z3.Z3_UNINTERPRETED_SORT:
                sorts.setdefault(node.sort().get_id(), node.sort())
            if _is_uninterpreted(node):
                decl = node.decl()
                int_symbols |= kind == z3.Z3_INT_SORT
                role = ("predicate" if kind == z3.Z3_BOOL_SORT
                        else "function" if node.num_args() else "constant")
                symbols.setdefault((role, str(decl.name()), _signature(decl)), decl)
            stack.extend(reversed(node.children()))

        if int_symbols and real_terms:
            raise TypeError(
                "from_z3: the text has integer variables, constants or function values and real terms. A "
                "formula of the kit is about one domain of numbers and cannot say that a number is an "
                "integer, so neither reading (all reals, all integers) is the text. Declare every number "
                "over one of the two sorts.")
        self._arithmetic = arithmetic
        self._several = len(sorts) + arithmetic > 1
        self._sorted = self._several and binders
        if self._sorted:
            for role, name, signature in symbols:
                if role == "function" and signature[-1] in quantified:
                    raise TypeError(
                        f"from_z3: the text has several sorts, quantifies over the sort "
                        f"{str(sorts[signature[-1]].name())!r} and applies the function {name!r}, whose value "
                        f"lies in it. A formula of the kit has one domain and cannot say that the value of a "
                        f"function is in a sort. State the text over one sort, or with a predicate in the "
                        f"place of the function.")
        self._name_symbols(symbols, bound)
        self._name_sorts(sorts)

    def _name_symbols(self, symbols, bound: Set[str]) -> None:
        """Give every symbol of the text a name of its own; see the module docstring, "Names"."""
        nullary = {name for role, name, _ in symbols if role == "constant"}
        # What a kit writer marks (``x!v``) is a name of ONE sort: a text over several is read as it is written.
        marked = set() if self._several else {name for name in nullary if kit_name_of_z3_symbol(name)[1]}
        self._variables = frozenset(bound | marked)
        readings = {name: name for name in nullary} if self._several else _constant_readings(nullary - marked)
        self._taken = {name for _, name, _ in symbols} | set(readings.values()) | bound
        self._names: Dict[tuple, str] = {}
        used: Set[Tuple[str, str, int]] = set()
        for key in symbols:
            role, name, signature = key
            if role == "constant" and name in marked:
                continue
            reading = readings[name] if role == "constant" else name
            arity = len(signature) - 1
            if (role, reading, arity) in used or self._has_a_meaning(role, reading, arity):
                reading = self._fresh_name(reading)
            used.add((role, reading, arity))
            self._names[key] = reading
        self._unary = {name for role, name, arity in used if role == "predicate" and arity == 1}

    def _has_a_meaning(self, role: str, name: str, arity: int) -> bool:
        """Whether the kit reads a symbol of this name as something else than a symbol of the user's."""
        if role == "predicate" and (name in ("=", "≠") or (arity == 0 and is_truth_constant(Atom(name, ())))):
            return True
        return self._arithmetic and (role, name, arity) in _ARITHMETIC_NAMES

    def _name_sorts(self, sorts) -> None:
        """Name the declared sorts. A sort of the kit IS the unary predicate of its name, so it takes neither
        the name of such a predicate nor that of another sort."""
        self._sorts: Dict[int, str] = {}
        self._taken.update(str(sort.name()) for sort in sorts.values())
        for key, sort in sorts.items():
            name = str(sort.name())
            if name in self._unary or name in self._sorts.values():
                name = self._fresh_name(name)
            self._sorts[key] = name

    def _fresh_name(self, name: str) -> str:
        """``name_2``, ``name_3``, ...: the first that no symbol of the text has."""
        number = 2
        while f"{name}_{number}" in self._taken:
            number += 1
        self._taken.add(f"{name}_{number}")
        return f"{name}_{number}"

    def _free_indices(self, expr) -> FrozenSet[int]:
        """The de Bruijn indices of the variables that ``expr`` leaves unbound."""
        key = expr.get_id()
        if key not in self._free:
            if z3.is_var(expr):
                found = frozenset((z3.get_var_index(expr),))
            elif z3.is_quantifier(expr):
                inner = expr.num_vars()
                found = frozenset(i - inner for i in self._free_indices(expr.body()) if i >= inner)
            else:
                found = frozenset().union(*map(self._free_indices, expr.children()))
            self._free[key] = found
        return self._free[key]

    # --- formulas -----------------------------------------------------------------------------

    def read(self, expr) -> Node:
        """The node of ``expr``, a formula or a term."""
        if _is_bool(expr):
            return self._formula(expr, ())
        cases = self._cases(expr, ())
        if len(cases) > 1 or cases[0][0]:
            raise TypeError(
                "from_z3: a term with an ite in it has a counterpart only inside an atom, whose cases it "
                "splits; the kit has no conditional term.")
        return cases[0][1]

    def _formula(self, expr, scope: tuple) -> Node:
        """The formula of a Boolean expression. ``scope`` holds what the bound variables are read as, outermost first."""
        if z3.is_quantifier(expr):
            return self._quantifier(expr, scope)
        if z3.is_var(expr):
            return scope[len(scope) - 1 - z3.get_var_index(expr)]
        kind = expr.decl().kind()
        args = expr.children()
        if kind == z3.Z3_OP_TRUE:
            return TRUE
        if kind == z3.Z3_OP_FALSE:
            return FALSE
        if kind == z3.Z3_OP_NOT:
            return Not(self._formula(args[0], scope))
        if kind == z3.Z3_OP_AND:
            return _fold(And, [self._formula(arg, scope) for arg in args], TRUE)
        if kind == z3.Z3_OP_OR:
            return _fold(Or, [self._formula(arg, scope) for arg in args], FALSE)
        if kind == z3.Z3_OP_IMPLIES:
            return Implies(self._formula(args[0], scope), self._formula(args[1], scope))
        if kind == z3.Z3_OP_XOR:
            return _fold(Xor, [self._formula(arg, scope) for arg in args], FALSE)
        if kind == z3.Z3_OP_ITE:
            condition = self._formula(args[0], scope)
            return And(Implies(condition, self._formula(args[1], scope)),
                       Implies(Not(condition), self._formula(args[2], scope)))
        if kind in (z3.Z3_OP_EQ, z3.Z3_OP_IFF, z3.Z3_OP_DISTINCT) and args and _is_bool(args[0]):
            # The sort of the operands decides: on truth values, equality is ↔ and distinctness its negation.
            sides = [self._formula(arg, scope) for arg in args]
            if kind != z3.Z3_OP_DISTINCT:
                return Iff(*sides)
            return _pairwise(lambda left, right: Not(Iff(left, right)), sides)
        if kind == z3.Z3_OP_EQ:
            return self._atom(args, scope, lambda terms: Atom("=", terms))
        if kind == z3.Z3_OP_DISTINCT:
            return self._atom(args, scope,
                              lambda terms: _pairwise(lambda left, right: Atom("≠", [left, right]), terms))
        if kind in _ARITH_PRED:
            return self._atom(args, scope, lambda terms: Atom(_ARITH_PRED[kind], terms))
        if kind == z3.Z3_OP_UNINTERPRETED:
            name = self._symbol("predicate", expr.decl())
            return self._atom(args, scope, lambda terms: Atom(name, terms))
        raise _no_counterpart(expr)

    def _quantifier(self, expr, scope: tuple) -> Node:
        """A quantifier block: one binder of the kit per bound individual, the two instances per bound Boolean."""
        if expr.is_lambda():
            raise TypeError("from_z3: Z3 lambda terms have no first-order AST counterpart.")
        size, body = expr.num_vars(), expr.body()
        used = self._free_indices(body)
        # The outer variables that the body refers to. An inner binder of the same name would capture them.
        visible = {node.name for depth, node in enumerate(scope)
                   if isinstance(node, Variable) and size + len(scope) - 1 - depth in used}
        entries: List[Optional[Node]] = []
        binders = []
        booleans = []
        for i in range(size):
            sort, is_used = expr.var_sort(i), size - 1 - i in used
            if sort.kind() == z3.Z3_BOOL_SORT:
                if is_used:
                    booleans.append(i)
                entries.append(TRUE)
                continue
            _check_sort(sort)
            name = self._variable_name(expr.var_name(i))
            if name in visible:
                name = fresh_variable_like(name, self._taken | visible)
            if is_used:
                visible.add(name)
            variable = Variable(name)
            entries.append(variable)
            binders.append((variable, sort))

        universal = expr.is_forall()
        self._cases_open <<= len(booleans)
        if self._cases_open > _MAX_CASES:
            raise TypeError(
                f"from_z3: a quantifier over a Boolean is read as its two instances, and this text would need "
                f"more than {_MAX_CASES} copies of one sub-formula. The kit has no quantifier over a Boolean.")
        instances = []
        for values in range(1 << len(booleans)):
            for position, i in enumerate(booleans):
                entries[i] = FALSE if values >> position & 1 else TRUE
            instances.append(self._formula(body, scope + tuple(entries)))
        self._cases_open >>= len(booleans)
        result = _fold(And if universal else Or, instances, TRUE)
        for variable, sort in reversed(binders):
            result = self._bind("∀" if universal else "∃", variable, sort, result)
        return result

    def _bind(self, quantifier: str, variable: Variable, sort, body: Node) -> Node:
        """``body`` under a binder over ``sort``: sorted when the text has several sorts and this is a declared one."""
        if self._sorted and sort.kind() == z3.Z3_UNINTERPRETED_SORT:
            return SortedQuantifier(quantifier, variable, self._sorts[sort.get_id()], body)
        return Quantifier(quantifier, variable, body)

    # --- atoms and terms ----------------------------------------------------------------------

    def _atom(self, args, scope: tuple, build) -> Node:
        """The formula ``build(terms)`` over the terms ``args``, split into the cases of the ``ite`` in them.

        ``P(ite(C, a, b))`` is ``(C → P(a)) ∧ (¬C → P(b))``: exactly one case holds, so the
        conjunction of the implications is the atom, in every position.
        """
        cases = self._product(args, scope)
        if len(cases) == 1 and not cases[0][0]:
            return build(cases[0][1])
        formulas = []
        for conditions, terms in cases:
            literals = [self._formula(expr, scope) if holds else Not(self._formula(expr, scope))
                        for expr, holds in conditions.values()]
            formulas.append(Implies(_fold(And, literals, TRUE), build(terms)))
        return _fold(And, formulas, TRUE)

    def _product(self, args, scope: tuple):
        """The cases of several terms together: ``[(conditions, [term, ...])]``, contradictory ones left out."""
        result = [({}, [])]
        for arg in args:
            cases = self._cases(arg, scope)
            if len(cases) == 1 and not cases[0][0]:
                for _, terms in result:
                    terms.append(cases[0][1])
                continue
            combined = []
            for conditions, terms in result:
                for more, term in cases:
                    merged = _consistent(conditions, more)
                    if merged is not None:
                        combined.append((merged, terms + [term]))
            if len(combined) > _MAX_CASES:
                raise TypeError(
                    f"from_z3: the ite terms of one atom make more than {_MAX_CASES} cases. The kit has no "
                    f"conditional term, and the atom is read as the conjunction of its cases.")
            result = combined
        return result

    def _cases(self, expr, scope: tuple):
        """A term as ``[(conditions, node)]``: one entry, without conditions, for a term with no ``ite``."""
        if _is_bool(expr):
            raise TypeError(
                f"from_z3: the Boolean {_shown(expr)} stands in the place of a term. A term of the kit denotes "
                f"an individual, so a truth value as an argument has no counterpart.")
        _check_sort(expr.sort())
        if z3.is_var(expr):
            return [({}, scope[len(scope) - 1 - z3.get_var_index(expr)])]
        kind = expr.decl().kind()
        args = expr.children()
        if kind == z3.Z3_OP_ABS:
            condition = args[0] >= 0
            kind, args = z3.Z3_OP_ITE, [condition, args[0], -args[0]]
            self._exprs.extend(args)
        if kind == z3.Z3_OP_ITE:
            cases = []
            for holds, branch in ((True, args[1]), (False, args[2])):
                here = {args[0].get_id(): (args[0], holds)}
                for conditions, node in self._cases(branch, scope):
                    merged = _consistent(here, conditions)
                    if merged is not None:
                        cases.append((merged, node))
            return cases
        if z3.is_int_value(expr):
            return [({}, Number(expr.as_long()))]
        if z3.is_rational_value(expr):
            return [({}, Number(_numeral_of_rational(expr.numerator_as_long(), expr.denominator_as_long())))]
        if kind == z3.Z3_OP_TO_REAL:
            # The survey has refused integer symbols next to real terms, so this is a value built from numerals
            # with + - *, which is the same number among the reals.
            return self._cases(args[0], scope)
        if kind == z3.Z3_OP_UMINUS:
            return [(conditions, Function("-", terms)) for conditions, terms in self._product(args, scope)]
        if kind in _ARITH_FUNC and (args or _ARITH_FUNC[kind][1] is not None):
            name, neutral = _ARITH_FUNC[kind]
            return [(conditions, _fold_left(name, terms, neutral))
                    for conditions, terms in self._product(args, scope)]
        if kind != z3.Z3_OP_UNINTERPRETED:
            raise _no_counterpart(expr)
        if args:
            name = self._symbol("function", expr.decl())
            return [(conditions, Function(name, terms)) for conditions, terms in self._product(args, scope)]
        return [({}, self._constant(expr))]

    def _constant(self, expr) -> Node:
        """A free symbol of no arguments: a variable that ``to_z3`` wrote, a numeral, or a constant."""
        name = str(expr.decl().name())
        if name in self._variables and ("constant", name, _signature(expr.decl())) not in self._names:
            return Variable(self._variable_name(name))
        reading = self._symbol("constant", expr.decl())
        if expr.sort_kind() != z3.Z3_UNINTERPRETED_SORT:
            return Constant(reading)
        if self._sorted:
            return SortedConstant(reading, self._sorts[expr.sort().get_id()])
        # A numeral is written among the symbols of the one sort of a kit formula; in a text over several
        # sorts ``|5|`` is a symbol of its sort like any other.
        return Constant(reading) if self._several else _const_or_number(reading)

    def _symbol(self, role: str, decl) -> str:
        """The name that the survey gave a declared symbol."""
        return self._names[(role, str(decl.name()), _signature(decl))]

    def _variable_name(self, name) -> str:
        """The name of a bound variable, or of a free symbol ``x!v``; as it is written in a text over several sorts."""
        return str(name) if self._several else _variable_name(name, self._variables)


def _pairwise(build, parts) -> Node:
    """The conjunction of ``build(left, right)`` over the pairs of ``parts`` (``$true`` when there is no pair)."""
    return _fold(And, [build(parts[i], parts[j])
                       for i in range(len(parts)) for j in range(i + 1, len(parts))], TRUE)


def _fold_left(name: str, terms, neutral) -> Node:
    """``((a name b) name c) ...``: the binary applications that an n-ary ``name`` abbreviates."""
    if not terms:
        return Number(neutral)
    result = terms[0]
    for term in terms[1:]:
        result = Function(name, [result, term])
    return result


def _consistent(first: dict, second: dict) -> Optional[dict]:
    """The two sets of conditions together, or None when they ask one condition to hold and to fail."""
    for key, (_, holds) in second.items():
        if key in first and first[key][1] != holds:
            return None
    return {**first, **second}


def _check_sort(sort) -> None:
    """Refuse a sort whose elements Z3 gives a meaning to that the kit does not have."""
    if sort.kind() not in _READ_SORTS:
        raise TypeError(
            f"from_z3: the sort {sort} is interpreted by Z3 and has no first-order AST counterpart: its "
            f"elements are not the individuals of an arbitrary domain. Only declared sorts, Int, Real and "
            f"Bool are read.")


def _shown(expr) -> str:
    """The text of ``expr`` for a message, cut when it is long."""
    text = " ".join(expr.sexpr().split())
    return text if len(text) <= 80 else text[:77] + "..."


def _no_counterpart(expr) -> TypeError:
    """The refusal of an operator that Z3 interprets and the kit has no node for."""
    name = str(expr.decl().name())
    hint = (" The kit's '/' is the division of the reals, which is another function." if name == "div" else "")
    return TypeError(
        f"from_z3: the operator {name!r} in {_shown(expr)} is unsupported: Z3 interprets it, and it has no "
        f"first-order AST counterpart. Reading it as a symbol of that name would drop its meaning.{hint}")


def from_z3(expr) -> Node:
    """Convert a Z3 expression (``z3.ExprRef``) into a toolkit :class:`Node`.

    The inverse of :meth:`Node.to_z3`; meaning-preserving (see the module docstring for what
    is read how, and for the inherent Z3 lossiness around free variables / constants / numbers).

    Raises:
        TypeError: on a Z3 construct with no first-order toolkit counterpart: an operator or a
            sort that Z3 interprets and the kit does not (named in the message), a Boolean in the
            place of a term, integer symbols next to real terms, or a text over several sorts with a
            function into a quantified one.
        ValueError: a rational numeral that no :class:`Number` holds exactly: a fraction with
            more than 15 significant digits or no decimal text at all (the rule is that of a
            decimal text in every other reader). It is refused, never read as the nearest float.
    """
    return _TextReader([expr]).read(expr)


def parse_smtlib(text: str) -> list:
    """Parse an SMT-LIB2 string and return its assertions as toolkit :class:`Node`\\ s.

    Uses Z3's own SMT-LIB2 parser (``z3.parse_smt2_string``) to read the assertions,
    then converts each with :func:`from_z3`. The text is parsed in a Z3 context of its own:
    a recursive function it defines (``define-fun-rec``) belongs to the context for as long as
    that lives, and in the shared one it would turn up in the countermodels of later problems.

    Args:
        text: SMT-LIB2 source (``declare-fun`` / ``assert`` … ).

    Returns:
        A list of :class:`Node`, one per top-level ``assert``.
    """
    return _from_assertions(z3.parse_smt2_string(text, ctx=z3.Context()))


def load_smtlib(path: str) -> list:
    """Read an SMT-LIB2 (``.smt2``) file and :func:`parse_smtlib` its contents."""
    return _from_assertions(z3.parse_smt2_file(path, ctx=z3.Context()))


def _from_assertions(vector) -> list:
    """:func:`from_z3` of every assertion of ``vector``, naming one symbol alike in all of them.

    One :class:`_TextReader` looks at the whole text, so that a symbol is read under one name
    wherever it occurs, whichever of the assertions bind a variable of that name, and two symbols
    of the text are never read as one name.
    """
    assertions = list(vector)
    reader = _TextReader(assertions)
    return [reader.read(assertion) for assertion in assertions]


def to_smtlib(formula: Node, premises: Sequence[Node] = (), *, logic: str = "ALL") -> str:
    """Render ``premises`` and ``formula`` as one standalone SMT-LIB2 problem.

    The general inverse of :func:`parse_smtlib`: each of ``premises`` then
    ``formula`` becomes its OWN top-level ``(assert ...)`` command (not one
    folded ``(∧ premises) → formula`` implication) — that is what
    :func:`parse_smtlib` reads back (one :class:`Node` per top-level
    ``assert``), and it is the more idiomatic reading of a standalone
    SMT-LIB2 problem: a list of asserted facts, not a single implication
    that happens to encode an entailment question. Logically nothing is
    lost either way (an SMT solver conjoins every assertion regardless of
    how many ``(assert ...)`` commands they arrived in) — see
    :func:`~atp.cvc5_backend._sanitize_many_for_smtlib`'s docstring for the
    sibling design decision this mirrors.

    This is deliberately NOT built as ``to_z3()`` + ``z3.Solver.to_smt2()``
    alone: that combination is unsound for a symbol name that is pure ASCII
    and digit-leading (``2008SummerOlympics``) or that IS one of SMT-LIB2's
    own reserved words (``let``, ``forall``, ...) — Z3's own serialiser
    quotes every OTHER illegal name correctly (including any non-ASCII one)
    but silently emits these two kinds unquoted, producing ``.smt2`` text
    that fails to parse back (reproduced live; see
    :mod:`atp.cvc5_backend`'s module docstring). So every name across
    ``premises`` and ``formula`` is first sanitised against ONE SHARED name
    map — :func:`~atp.cvc5_backend._sanitize_many_for_smtlib`, promoted from
    :class:`Cvc5Backend`'s own already-proven translation rather than
    reimplemented here — so a symbol used in more than one formula renames
    consistently, before any of them reaches ``to_z3()``. A counting quantifier is
    expanded before the renaming (the witnesses are then names of the problem like any
    other, and are never spelled like a predicate, a function, a constant or a sort of
    it: in this text a bound variable and the symbol it shadows are one identifier).

    Args:
        formula: the goal (or the only formula, when ``premises`` is empty).
        premises: additional formulas, each asserted on its own line ahead
            of ``formula``'s.
        logic: the SMT-LIB2 logic string emitted on the leading
            ``(set-logic ...)`` command (default ``"ALL"`` — safe for
            anything ``to_z3()`` can produce: one uninterpreted sort with
            equality plus uninterpreted functions/predicates, never genuine
            interpreted arithmetic).

    Returns:
        SMT-LIB2 source text: ``(set-logic ...)``, the ``declare-sort``/
        ``declare-fun`` preamble Z3's own ``Solver.to_smt2()`` derives from
        the declarations actually used, one ``(assert ...)`` per premise
        then the goal, and a trailing ``(check-sat)``.

    **Symbols.** A symbol is a predicate, a function or a variable at one arity, so
    ``P(a)`` and ``P(a, b)``, a predicate and a function of one name, a variable and a
    constant of one name, are written under different names (the second and every later
    one gets a token such as ``P_2``; two declarations of one name are an error in
    SMT-LIB2). A name that is a symbol of an SMT-LIB theory (``+``, ``select``,
    ``str.len``, ...) is renamed too, so the text is the same whatever the logic of the
    reading solver, and so is a constant or a variable whose name ends in ``!v`` or ``!c``
    (the reader decodes such a symbol as a variable or as another constant), and so is a
    symbol spelled like a name that Z3's printer mints for a shared sub-term (``$x24``,
    ``?x10``: the printer writes ``(let (($x24 ...)) ...)`` without looking at the symbols the
    text declares, and would shadow a declared symbol of that spelling inside the ``let``). A
    symbol that is renamed is written under its token and read back under it. A numeral is
    the constant of its value: ``1`` and ``1.0`` are one. Every formula is one
    ``(assert ...)``, a truth constant included.

    Raises:
        NotImplementedError: ``formula`` or a premise uses a construct with
            no first-order SMT-LIB2 encoding (second/third-order
            quantification, modal/hybrid/linear/Lambek/team operators, ...)
            — the exact refusal :meth:`Node.to_z3` itself raises for it,
            reused rather than reimplemented (see the ``to_z3`` overrides in
            ``fol/_so_nodes.py``, ``fol/_modal_nodes.py``, etc.), with one
            sentence appended naming this entry point; or the problem holds a
            numeral and a constant of the same text (``Number(1)`` and
            ``Constant('1')``), which are one symbol; or a counting quantifier has a bound
            above 500, which :meth:`~unicode_logic_kit.fol.nodes.Count._expand` refuses by
            naming the bound (a bound up to 500 is written: its expansion is that many
            nested quantifiers, and nothing here recurses on it).
    """
    # Lazy import: atp/__init__.py imports this module before cvc5_backend
    # (which itself imports atp.protocol, which imports cvc5_backend again at
    # its own bottom to register it) — importing cvc5_backend at THIS
    # module's top level would run into that chain mid-load and fail with a
    # partial-module ImportError. By the time to_smtlib() is actually
    # called, package import has long finished, so this is safe.
    from .cvc5_backend import _lower_counting_for_smtlib, _sanitize_many_for_smtlib

    # The counting quantifiers are expanded BEFORE the sanitiser renames the symbols: their
    # witnesses are then names of the problem like any other and are kept apart from every
    # predicate, function, constant and sort (one namespace in the text).
    all_nodes, _ = _lower_counting_for_smtlib(list(premises) + [formula])
    sanitised_nodes, _name_map = _sanitize_many_for_smtlib(all_nodes)
    # The sanitiser has given every variable and every constant a name of its own, so the
    # environment writes a variable as it is named and the text holds those names.
    env = Z3Env(variables_apart=False)
    try:
        z3_exprs = [node.to_z3(env) for node in sanitised_nodes]
    except NotImplementedError as exc:
        raise NotImplementedError(
            f"{exc} SMT-LIB2 export is first-order only."
        ) from exc

    solver = z3.Solver()
    for expr in z3_exprs:
        solver.add(expr)
    text = solver.to_smt2()
    if z3_exprs and z3.is_true(z3_exprs[-1]):
        # ``Solver.to_smt2`` prints its LAST assertion as the formula of a benchmark, and the
        # printer leaves out a formula that is ``true``: the text would have no ``(assert true)``
        # for a problem that ends in a truth constant (a lone ``⊤`` has no assertion at all), and
        # would read back as fewer formulas than were written.
        text = _benchmark_text(z3_exprs)
    return f"(set-logic {logic})\n{text}"


def _benchmark_text(exprs) -> str:
    """The SMT-LIB2 text of ``exprs``, one ``(assert ...)`` each, a ``true`` among them too.

    What ``Solver.to_smt2`` prints, with every expression handed over as an assumption of the
    benchmark and none as its formula, so that the printer writes all of them.
    """
    context = z3.main_ctx()
    assumptions = (z3.Ast * len(exprs))()
    for i, expr in enumerate(exprs):
        assumptions[i] = expr.as_ast()
    return z3.Z3_benchmark_to_smtlib_string(
        context.ref(), "benchmark generated from python API", "", "unknown", "",
        len(exprs), assumptions, z3.BoolVal(True, context).as_ast())
