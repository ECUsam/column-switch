"""Small linear algebra over F_23. Matrices are tuples of rows.

A saved table is a tuple of COLUMNS. Reading its j-th entry gives all
message rows at code position j. None means that column is absent.
"""
from math import prod

P = 23


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True)) % P


def add(a, b):
    return tuple((x + y) % P for x, y in zip(a, b, strict=True))


def scale(c, a):
    return tuple(c * x % P for x in a)


def transpose(rows):
    return tuple(zip(*rows, strict=True))


def combine(weights, rows):
    """Weighted sum of rows."""
    return tuple(dot(weights, col) for col in transpose(rows))


def chi(point):
    """Boolean interpolation weights. The first coordinate is the high bit."""
    weights = (1,)
    for r in point:
        weights = tuple(w * a % P for w in weights for a in (1 - r, r))
    return weights


def lagrange_row(j, k):
    """Evaluate at j given the values at 0,...,k-1."""
    def basis(i):
        factors = ((j - u) * pow(i - u, -1, P) for u in range(k) if u != i)
        return prod(factors) % P
    return tuple(basis(i) for i in range(k))


def encode(rows, D):
    """For generator row d_j, store the whole column X d_j."""
    return tuple(tuple(dot(row, d) for row in rows) for d in D)


def support(table, D, weights, message):
    """All present matches of the scalar contraction. No sampling here."""
    return tuple(j for j, (col, d) in enumerate(zip(table, D, strict=True))
                 if col is not None and dot(weights, col) == dot(d, message))


# Two unrelated generators. D0 interpolates 16 values to 20 positions.
# D1 maps (a,b) to (a+b, a+2b, 2a+b, a-b, 2a+3b).
D0 = tuple(lagrange_row(j, 16) for j in range(20))
D1 = ((1, 1), (1, 2), (2, 1), (1, P-1), (2, 3))
T0, T1 = 19, 4
