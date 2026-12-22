"""Every way into a decision reads a deeply nested formula the way ``api.prove`` does.

Most readers of a formula (a translation into a solver, a serialiser, an evaluator) recurse over
it, and the interpreter's recursion limit stops them at a nesting of a few hundred levels: a
conjunction of 1500 atoms is nested that deep. :func:`unicode_logic_kit.api.prove` calls them on a
worker thread whose stack and recursion limit are sized for the nesting. The other entry points of
this package (a single backend run, the portfolio, an incremental session, the ``bool`` functions
over Z3) go the same way through this module, so that whether a formula is decided does not depend
on the entry point.
"""

import functools
from typing import Callable, Iterable, TypeVar

from ..fol.nodes import Node

__all__ = ["call_reading", "reads_deep_formulas"]

T = TypeVar("T")


def call_reading(formulas: Iterable[Node], function: Callable[[], T]) -> T:
    """``function()``, called where a formula nested as deeply as ``formulas`` can be read.

    On the calling thread for an ordinary formula, and for a call that is already on such a
    worker thread.
    """
    from ..api import _call_deep, _nesting_depth         # lazy: api imports this package

    return _call_deep(_nesting_depth(*formulas), function)


def _formulas_in(arguments: Iterable[object]) -> list:
    """The formulas among the arguments of a call, those inside a list or tuple of them too."""
    found = []
    for argument in arguments:
        if isinstance(argument, Node):
            found.append(argument)
        elif isinstance(argument, (list, tuple)):
            found.extend(item for item in argument if isinstance(item, Node))
    return found


def reads_deep_formulas(function: Callable[..., T]) -> Callable[..., T]:
    """Decorator: run ``function`` through :func:`call_reading` over the formulas it is given."""
    @functools.wraps(function)
    def call(*args, **kwargs):
        return call_reading(_formulas_in([*args, *kwargs.values()]),
                            lambda: function(*args, **kwargs))
    return call
