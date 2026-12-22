"""The text a prover process left behind when it ran out of time (the Isabelle and the Lean runner)."""

import subprocess
from typing import Union

__all__ = ["stream_text", "timeout_output"]


def stream_text(stream: Union[bytes, str, None]) -> str:
    """One output stream of a ``subprocess.TimeoutExpired`` as text.

    On POSIX the exception carries bytes, also for a process that was started in text mode, and
    ``None`` for a stream on which nothing came; on Windows it carries text. So each stream is
    read on its own, before anything is joined.
    """
    if stream is None:
        return ""
    return stream.decode("utf-8", "replace") if isinstance(stream, bytes) else stream


def timeout_output(expired: subprocess.TimeoutExpired, seconds: float) -> str:
    """Both streams of ``expired`` and the line that says the wall clock ended the run."""
    return (stream_text(expired.stdout) + stream_text(expired.stderr)
            + f"\n[runner] wall-clock timeout after {seconds}s\n")
