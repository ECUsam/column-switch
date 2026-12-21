"""Rigorous 96 KiB overflow intervals for selected Simple 4/2/2 schedules.

Run with Python 3.10+ and assertions enabled. The four index streams are
independent and uniform with replacement. Count commitment and proof together.
"""

from fractions import Fraction
from itertools import accumulate
from math import comb


# Units are 32-byte digests. A queried head leaf costs eight units, a tail
# leaf six. The fixed part includes the commitment and all four nonces.
TREES = ((18, 8), (15, 6), (14, 6), (13, 6))
FIXED = 4072
LIMIT = 96*1024
MAX_UNITS = (LIMIT-FIXED)//32
SCHEDULES = (
    (78, 55, 28, 18),
    (78, 55, 28, 19),
    (78, 55, 28, 20),
    (78, 55, 29, 18),
    (78, 55, 29, 19),
    (78, 55, 30, 18),
    (78, 56, 28, 18),
    (78, 56, 28, 19),
    (78, 56, 29, 18),
    (78, 57, 28, 18),
    (79, 55, 28, 18),
    (79, 55, 28, 19),
    (79, 55, 29, 18),
    (79, 56, 28, 18),
)

# A polynomial is stored as (offset, packed unsigned coefficients). Each
# coefficient lower-bounds its true probability after division by SCALE.
# At a node with s draws the sum before rescaling has l1 norm at most
# SCALE^2 * 2^s. A slot wider than 2*PRECISION+s bits prevents carries, so
# integer multiplication and addition implement exact polynomial arithmetic.
PRECISION = 42
SCALE = 1 << PRECISION
SLOT_BYTES = 21
BITS = 8*SLOT_BYTES


def coefficients(packed, shift):
    """Unpack and round each coefficient down independently."""
    size = (packed.bit_length()+BITS-1)//BITS
    raw = packed.to_bytes(size*SLOT_BYTES, "little")
    result = [int.from_bytes(raw[i:i+SLOT_BYTES], "little") >> shift
              for i in range(0, len(raw), SLOT_BYTES)]
    assert 0 < sum(result) <= SCALE
    return result


def split(children, draws):
    """Mix conditional child costs over a Binomial(draws, 1/2) split."""
    assert 0 < draws < BITS-2*PRECISION
    terms = []
    for left in range(draws//2+1):
        right = draws-left
        i, x = children[left]
        j, y = children[right]
        weight = comb(draws, left)*(1 if left == right else 2)
        terms.append((i+j, x*y*weight))
    offset = min(index for index, _ in terms)
    packed = sum(value << ((index-offset)*BITS) for index, value in terms)
    # Divide by 2^draws for the split and by SCALE for the product.
    dist = coefficients(packed, PRECISION+draws)
    start = next(i for i, x in enumerate(dist) if x)
    return offset+start, sum(x << (i*BITS) for i, x in enumerate(dist[start:]))


def tree(height, width, counts):
    # F(d,0)=x represents an unopened sibling. F(0,s)=x^width for s>0
    # represents the single leaf sent even if it is queried multiple times.
    unopened = (1, SCALE)
    largest = max(counts)
    assert height >= 1 and min(counts) > 0
    layer = [unopened] + [(width, SCALE)]*largest
    for _ in range(1, height):
        layer = [unopened] + [split(layer, s) for s in range(1, largest+1)]
    return {s: split(layer, s) for s in counts}


def pair(a, b):
    """Convolve two independent trees and round down once."""
    return a[0]+b[0], coefficients(a[1]*b[1], PRECISION)


def overflow(trees):
    left, x = pair(trees[0], trees[1])
    right, y = pair(trees[2], trees[3])
    remaining = MAX_UNITS-left-right
    # Sum all products at or below the byte limit with no further rounding.
    cdf = list(accumulate(y))
    below = sum(p*cdf[min(remaining-i, len(y)-1)]
                for i, p in enumerate(x) if i <= remaining)
    above = sum(x)*sum(y)-below
    # Both events were rounded down. Charge ALL missing mass to overflow
    # for the upper endpoint, and none of it for the lower endpoint.
    lo, hi = Fraction(above, SCALE**2), 1-Fraction(below, SCALE**2)
    assert 0 <= lo <= hi <= 1 and hi-lo < Fraction("4.3e-10")
    return lo, hi


def intervals():
    tables = [tree(h, w, {row[i] for row in SCHEDULES})
              for i, (h, w) in enumerate(TREES)]
    return {row: overflow([tab[s] for tab, s in zip(tables, row)])
            for row in SCHEDULES}


def display(p, upward):
    """Print probabilities, not percentages, rounded outward to 12 places."""
    d = 10**12
    value, tail = divmod(p.numerator*d, p.denominator)
    value += int(upward and tail != 0)
    return f"{value//d}.{value%d:012d}"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O or PYTHONOPTIMIZE.")
    assert MAX_UNITS == 2944
    print("s0 s1 s2 s3  P(bytes > 98304) lower and upper")
    for row, (lo, hi) in intervals().items():
        assert hi < Fraction(1, 20) if row == (78, 55, 28, 18) else lo > Fraction(1, 20)
        print(*row, display(lo, False), display(hi, True))
