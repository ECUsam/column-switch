"""01  See Sections 1 and 4.1. Count exact supports over all 529 projections."""
from collections import Counter
from fractions import Fraction
from itertools import product

from example import TAPE, X
from field import D0, P, T0, add, combine, encode, support


def delayed_choice(draws):
    """Warm-up with two abstract sets, one candidate for the entire batch."""
    left, right = set(range(4)), set(range(2, 6))
    batches = list(product(range(8), repeat=draws))
    early = max(sum(set(q) <= s for q in batches) for s in (left, right))
    late = sum(set(q) <= left or set(q) <= right for q in batches)
    return Fraction(early, len(batches)), Fraction(late, len(batches))


def perturbed():
    """Local thought experiment. All subsequent lessons use the clean X."""
    table = list(encode(X, D0))
    table[16] = add(table[16], (2, -1))
    table[17] = add(table[17], (0, 1))
    return tuple(table)


def census():
    # X^T pi already agrees at 18 positions. A different degree < 16
    # polynomial with >= 19 hits would share >= 17 values with it.
    # Hence this one candidate suffices to find ALL supports of size >= 19.
    table = perturbed()
    counts = Counter()
    for pi in product(range(P), repeat=2):
        S = support(table, D0, pi, combine(pi, X))
        if len(S) >= T0:
            counts[S] += 1
    return counts


def main():
    print("01  Exact supports")
    for draws in (1, 2):
        early, late = delayed_choice(draws)
        print(f"    {draws} draw(s)    fixed {early}    choose afterwards {late}")
    x = combine(TAPE.pi, X)
    S = support(perturbed(), D0, TAPE.pi, x)
    print(f"    x = {x}")
    print(f"    pi = {TAPE.pi}    nonmatches {sorted(set(range(20)) - set(S))}")
    counts = census()
    for S, count in sorted(counts.items()):
        outside = sorted(set(range(20)) - set(S))
        print(f"    nonmatches {str(outside):4}    {count:2}/{P**2} projections")
    # All qualifying sets contain the 16 systematic positions. Each extra
    # perturbed column in S adds one independent residual direction.
    mass = sum(Fraction(1, P ** len(set(S) & {16, 17})) for S in counts)
    print(f"    support mass = {mass}    qualifying fraction = {sum(counts.values())}/{P**2}")


if __name__ == "__main__":
    main()
