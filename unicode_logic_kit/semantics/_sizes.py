"""The size of an enumeration, compared with a bound without building the number.

A finite search counts its candidates before it starts, and refuses or skips a size that has too
many. The counts are towers of powers: a unary third-order predicate over ``n`` elements has
``2 ** (2 ** n)`` interpretations, a ``k``-place relation ``2 ** (n ** k)``. For an input far above
the bound the number itself is what does not fit in memory (``2 ** (2 ** 45)``), and one of a few
thousand digits cannot be printed (Python refuses the conversion). So a count is exact as long as it
has at most :data:`MAX_EXACT_BITS` bits, and ``math.inf`` ("more than can be written down") above
that. No search enumerates anything near that many candidates, so a comparison ``count > bound``
gives the right answer either way.
"""

import math
from typing import Iterable, Union

__all__ = ["Count", "MAX_EXACT_BITS", "power", "times", "size_text"]

#: A number of candidates: an exact ``int``, or ``math.inf`` for one too large to build.
Count = Union[int, float]

#: The bits of the largest count that is built as an ``int``.
MAX_EXACT_BITS = 1 << 14


def power(base: Count, exponent: Count) -> Count:
    """``base ** exponent`` for a natural ``base`` and ``exponent``, or ``math.inf``."""
    if exponent == 0 or base == 1:
        return 1
    if base == 0:
        return 0
    if base == math.inf or exponent == math.inf:
        return math.inf
    assert isinstance(base, int) and isinstance(exponent, int)
    # base >= 2 ** (bits - 1), so the power has more than (bits - 1) * exponent bits.
    if (base.bit_length() - 1) * exponent > MAX_EXACT_BITS:
        return math.inf
    return base ** exponent


def times(factors: Iterable[Count]) -> Count:
    """The product of ``factors``, or ``math.inf``; ``0`` if one of them is ``0``."""
    total: Count = 1
    for factor in factors:
        if factor == 0:
            return 0
        if total == math.inf or factor == math.inf:
            total = math.inf        # go on: a later factor may be 0
            continue
        total = total * factor
        if isinstance(total, int) and total.bit_length() > 2 * MAX_EXACT_BITS:
            total = math.inf
    return total


def size_text(count: Count) -> str:
    """``count`` for a message: its digits, or a power of two for a number of more than 20 digits."""
    if count == math.inf:
        return f"more than 2 ** {MAX_EXACT_BITS}"
    assert isinstance(count, int)
    if count.bit_length() <= 65:
        return str(count)
    exponent = count.bit_length() - 1
    return f"2 ** {exponent}" if count == 1 << exponent else f"more than 2 ** {exponent}"
