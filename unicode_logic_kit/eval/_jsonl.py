"""Appending rows to a line-based results file that an interrupted run may have cut.

A run that is stopped while it writes leaves a last line without its end. What is appended after
it must start a line of its own, or the new row is glued to the remnant and neither can be read.
"""

import json
import os
from typing import Iterable

_BLOCK = 1 << 16


def finish_last_line(path: str) -> None:
    """Make ``path`` end with a complete line, if it exists and does not.

    A last line that is a whole JSON value and only lacks its line break gets the break; any
    other remnant is cut off (it was never a row that a reader could read).
    """
    if not os.path.exists(path):
        return
    with open(path, "rb+") as handle:
        end = handle.seek(0, os.SEEK_END)
        if end == 0:
            return
        handle.seek(end - 1)
        if handle.read(1) == b"\n":
            return
        remnant = b""
        start = end                          # where the last line starts, once it is found
        while start > 0 and b"\n" not in remnant:
            start = max(0, start - _BLOCK)
            handle.seek(start)
            remnant = handle.read(end - start)
        cut = remnant.rfind(b"\n") + 1
        line = remnant[cut:]
        try:
            json.loads(line.decode("utf-8"))
        except ValueError:                   # not UTF-8, or not JSON: a row cut in the middle
            handle.truncate(start + cut)
        else:
            handle.seek(end)
            handle.write(b"\n")


def append_rows(path: str, rows: Iterable[dict]) -> None:
    """Append ``rows`` to the JSONL file ``path``, one line each, after a complete last line."""
    finish_last_line(path)
    with open(path, "ab") as handle:
        for row in rows:
            handle.write(_line(row) + b"\n")


def _line(row: dict) -> bytes:
    try:
        return json.dumps(row, ensure_ascii=False).encode("utf-8")
    except UnicodeEncodeError:               # a lone surrogate has an escape and no UTF-8 form
        return json.dumps(row).encode("ascii")
