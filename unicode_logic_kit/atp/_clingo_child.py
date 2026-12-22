"""Ground and solve one ASP program: in this process, or as the whole program of a child process.

Grounding is one call into clingo that nothing can interrupt, and its cost grows with the domain
size to the power of the variables of a rule. A search with a time limit therefore runs a program
with a large grounding in a child interpreter, which is killed at the limit.
:mod:`~unicode_logic_kit.atp.clingo_backend` imports :func:`ground_and_solve` for the small ones and
hands the text of this file to the child for the others. So the file needs nothing but clingo and the
standard library.
"""

import json
import sys


def ground_and_solve(program, seconds=None):
    """The first stable model of ``program``: ``("sat", [(name, (number, ...)), ...])`` with the
    shown atoms, ``("unsat", None)``, or ``("timeout", None)`` when solving (not grounding) took
    longer than ``seconds``.

    A timeout cancels the asynchronous handle; ``handle.get()`` afterwards still returns a genuine
    result if the solver finished right around the cancellation, so only a search that was really
    interrupted is a timeout. ``seconds=None`` waits until the search ends.
    """
    import clingo

    ctl = clingo.Control(logger=lambda code, message: None)
    ctl.configuration.solve.models = 1
    ctl.add("base", [], program)
    ctl.ground([("base", [])])
    found = []

    def on_model(model):
        found.append([(symbol.name, tuple(argument.number for argument in symbol.arguments))
                      for symbol in model.symbols(shown=True)])

    with ctl.solve(on_model=on_model, async_=True) as handle:
        if not handle.wait(seconds):
            handle.cancel()
        result = handle.get()
    if result.satisfiable:
        return "sat", (found[0] if found else [])
    if result.unsatisfiable:
        return "unsat", None
    return "timeout", None


if __name__ == "__main__":
    print(json.dumps(ground_and_solve(sys.stdin.read())))
