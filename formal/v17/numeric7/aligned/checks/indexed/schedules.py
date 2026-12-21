"""Conditional work/size frontier for the fixed four trees, using exact rational arithmetic."""
from fractions import Fraction as F
from functools import cache
from itertools import product

from check import C, DELTA, H, K, N, Q, T, TAILS, merkle_bytes

ROWS = [(N, T, 256)] + [(r.n, 2*r.k, 192) for r in TAILS]
TARGET = F(874, 1000)
MIN_GATE = 1 << 44
BUDGET = 96 * 1024
FIXED = 4072


@cache
def gate(i, s):
    n, threshold, _ = ROWS[i]
    rate = F(threshold-1, n)**s + (F(28, Q)+DELTA[1] if i < 3 else 0)
    h = min(H-1, TARGET*H // (K*rate))
    return h, rate


@cache
def tree_size(i, s):
    n, _, width = ROWS[i]
    return merkle_bytes(n, s, width)


def size(schedule):
    return FIXED + sum(tree_size(i, s) for i, s in enumerate(schedule))


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    # Independent checks in check.py cover the fixed setup and non-draw fees.
    floor = tuple(next(s for s in range(28 if i < 3 else 1, 200)
                       if gate(i, s)[0] >= MIN_GATE) for i in range(4))
    assert floor == (78, 55, 28, 18)
    ranges = []
    for i, start in enumerate(floor):
        # Each new leaf can only increase bytes, and a duplicate costs zero.
        # As soon as a single coordinate exceeds the budget its whole upper
        # orthant is infeasible, with the other coordinates at their minima.
        s = start
        while size(floor[:i]+(s,)+floor[i+1:]) <= BUDGET:
            s += 1
        ranges.append(range(start, s))
    feasible = []
    for schedule in product(*ranges):
        wire = size(schedule)
        if wire > BUDGET:
            continue
        pairs = [gate(i, s) for i, s in enumerate(schedule)]
        gates, rates = zip(*pairs)
        assert min(gates) >= MIN_GATE and max(gates) < H
        alpha = max(h*r/H for h, r in pairs)
        a = F(K+1, 2*C)/(1-F(K-1, 2**1600))
        b = max(rates)*F(1+H*K, C)
        setup = F(10, 2**147) + F(24, 2**160)
        assert K*alpha <= TARGET
        assert K*(setup + max(alpha, F("0.375000001")/K + a + b)) < F("0.875020")
        trials = sum(F(H, h) for h in gates)
        feasible.append((wire, trials, schedule, gates))
    assert len(feasible) == 14
    best = None
    print("s0,s1,s2,s3,mean_kib,mean_trials,h0,h1,h2,h3")
    for wire, trials, schedule, gates in sorted(feasible):
        if best is None or trials < best:
            print(*schedule, f"{float(wire/1024):.9f}", f"{float(trials):.6f}", *gates, sep=",")
            best = trials
    assert min(feasible, key=lambda row: row[1])[2] == (79, 55, 28, 19)


if __name__ == "__main__":
    main()
