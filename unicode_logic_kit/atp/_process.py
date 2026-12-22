"""The one place where a prover backend starts another program.

Every backend that runs a tool (Vampire, E, Zipperposition, Prover9, Twee, nanoCoP-M, Leo-III,
MiniZinc, the child interpreter that prints cvc5's proof) and every probe that asks whether a tool
is there goes through :func:`run_tool`, because three things have to hold for all of them:

* **The tool never reads this process's standard input.** It is the null device unless the call
  hands the tool a text of its own. ``wsl.exe`` copies whatever waits on an inherited input into
  the Linux process, so a mere question "is E installed?" would swallow the requests of a program
  that reads its own standard input.
* **The output is UTF-8.** The problem files are written in UTF-8 and the provers print the names
  in them back as they were. Python would decode the output with the code page of the locale
  (cp1252 on most Windows hosts), which garbles a name or fails on it. A byte that is no UTF-8 is
  replaced, never fatal: a prover's message may cut a character of the input in half.
* **There is a time limit.**
"""

import re
import shlex
import subprocess
from typing import List, Mapping, Optional, Sequence

__all__ = ["run_tool", "to_wsl_path", "wsl_command"]

#: An argument no shell reads anything into (the characters :func:`shlex.quote` leaves alone).
_INERT = re.compile(r"[A-Za-z0-9_@%+=:,./-]+")


def _text(output) -> str:
    """The captured output as text (``subprocess`` hands back bytes or nothing after a timeout)."""
    if output is None:
        return ""
    return output.decode("utf-8", errors="replace") if isinstance(output, bytes) else output


def run_tool(command: Sequence[str], *, timeout: float, input: Optional[str] = None,
             env: Optional[Mapping[str, str]] = None) -> subprocess.CompletedProcess:
    """Run ``command`` and return its exit code, standard output and standard error as text.

    Args:
        command: the program and its arguments.
        timeout: seconds of wall-clock time after which the process is killed.
        input: the text for the tool's standard input; without it the input is empty (see the
            module docstring).
        env: the environment of the process; the caller's own when omitted.

    Raises:
        subprocess.TimeoutExpired: the process ran longer than ``timeout``.
        OSError: the program could not be started.
    """
    source = {"stdin": subprocess.DEVNULL} if input is None else {"input": input}
    done = subprocess.run(list(command), capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=timeout, env=env, **source)
    done.stdout, done.stderr = _text(done.stdout), _text(done.stderr)
    return done


def wsl_command(command: str, *arguments: str) -> List[str]:
    """The command line that runs ``command`` inside WSL with ``arguments`` as they are.

    ``wsl.exe tool args`` hands its line to the user's shell there. That finds the tool on the
    user's PATH and expands the ``~`` of ``~/bin/tool``, and it would also read an argument: a
    temporary folder below ``R&D`` or ``O'Neil`` ends the command or its quoting. So with an
    argument that holds anything a shell might read, the shell is given the tool's name alone and
    the arguments as its positional parameters, which it hands on unread.
    """
    if all(_INERT.fullmatch(argument) for argument in arguments):
        return ["wsl.exe", command, *arguments]
    word = command if command.startswith("~") else shlex.quote(command)
    return ["wsl.exe", "-e", "bash", "-lc", f'{word} "$@"', command, *arguments]


def to_wsl_path(windows_path: str) -> str:
    """Translate a Windows path to its WSL ``/mnt/...`` form via ``wslpath``.

    Backslashes are turned into forward slashes first: the WSL interop layer swallows
    backslashes in arguments (``C:\\Users\\…`` reaches ``wslpath`` as ``C:Users…`` with the
    separators gone), whereas ``wslpath`` accepts the forward-slash spelling ``C:/Users/…``.

    Raises:
        RuntimeError: ``wslpath`` printed no path.
    """
    done = run_tool(wsl_command("wslpath", "-u", windows_path.replace("\\", "/")), timeout=20)
    wsl_path = done.stdout.strip()
    if not wsl_path:
        raise RuntimeError(
            f"wslpath could not translate {windows_path!r} (is WSL available?): {done.stderr.strip()}")
    return wsl_path
