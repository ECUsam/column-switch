"""Exact size and overflow for the proposed 168-byte final opening.

Use Python 3.10+ without -O. The roots still bind full 192-byte final
leaves. This accounts for removing one reconstructible scalar per distinct
final leaf, with no extra framing. It makes no claim about the Rust parser.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, product
from math import comb

from check import C, H, K, merkle_bytes
from schedules import BUDGET, FIXED, MIN_GATE, ROWS, TARGET, gate
from wire_bounds import LIMIT, TREES, display

WIDTHS = (256, 192, 192, 168)
HEIGHTS = tuple(h for h, _ in TREES)
P78, P79 = (78, 55, 28, 19), (79, 55, 28, 19)
RISK_CAP = F(1, 20)


@cache
def tree_mean(i, draws):
    return merkle_bytes(1 << HEIGHTS[i], draws, WIDTHS[i])


def mean(row):
    return FIXED + sum(tree_mean(i, s) for i, s in enumerate(row))


def work(row):
    pairs = [gate(i, s) for i, s in enumerate(row)]
    gates, rates = zip(*pairs)
    assert min(gates) >= MIN_GATE and max(gates) < H and min(row[:3]) >= 28
    alpha = max(h*r/H for h, r in pairs)
    a = F(K+1, 2*C)/(1-F(K-1, 2**1600))
    b = max(rates)*F(1+H*K, C)
    setup = F(10, 2**147) + F(24, 2**160)
    assert K*alpha <= TARGET
    assert K*(setup + max(alpha, F("0.375000001")/K + a + b)) < F("0.875020")
    return sum(F(H, h) for h in gates)


def schedules():
    # New distinct leaves replace a single digest by a wider leaf and
    # possibly more digests. Thus wire size is nondecreasing pathwise.
    floor = tuple(next(s for s in range(28 if i < 3 else 1, 200)
                       if gate(i, s)[0] >= MIN_GATE) for i in range(4))
    assert floor == (78, 55, 28, 18)
    ranges = []
    for i, start in enumerate(floor):
        s = start
        while mean(floor[:i]+(s,)+floor[i+1:]) <= BUDGET:
            s += 1
        ranges.append(range(start, s))
    feasible = {row for row in product(*ranges) if mean(row) <= BUDGET}
    # Every infeasible row dominates a minimal point just outside the set.
    boundary = {row[:i]+(s+1,)+row[i+1:] for row in feasible
                for i, s in enumerate(row)} - feasible
    assert len(feasible) == 37
    return feasible, boundary


def subset_polynomials(height, largest):
    """G[h,k] counts k-subsets by the number of sibling digests.

    Contract the bottom children. For r occupied parents, k-r have both
    children occupied, and the 2r-k others each choose a side and add one
    digest. Thus G[h,k] = sum_r binom(r,k-r) (2x)^(2r-k) G[h-1,r].
    Disjoint slots store polynomial coefficients in one integer. Every
    intermediate coefficient is bounded by the total number of subsets.
    """
    assert 1 <= largest <= 1 << height
    stride = (height*largest+8)//8
    bits = 8*stride
    prev = [0, 1]  # G[0,1]=1
    for h in range(1, height+1):
        layer = [0]
        for k in range(1, min(largest, 1 << h)+1):
            poly = sum((comb(r, k-r)*prev[r]) << ((bits+1)*(2*r-k))
                       for r in range((k+1)//2, min(len(prev), k+1)))
            layer.append(poly)
        prev = layer
    result = {}
    for k, poly in enumerate(prev[1:], 1):
        raw = poly.to_bytes(stride*((poly.bit_length()+bits-1)//bits), "little")
        coeffs = [int.from_bytes(raw[j:j+stride], "little")
                  for j in range(0, len(raw), stride)]
        assert sum(coeffs) == comb(1 << height, k)
        result[k] = [(j, a) for j, a in enumerate(coeffs) if a]
    return result


def tree_pmfs(i, counts):
    """Count ordered draws exactly, accounting for all repeated indices."""
    h, width = HEIGHTS[i], WIDTHS[i]
    poly = subset_polynomials(h, max(counts))
    onto = [1]  # k! S(s,k) surjections onto a given k-set
    result = {}
    for s in range(1, max(counts)+1):
        onto.append(0)
        onto = [0]+[k*(onto[k-1]+onto[k]) for k in range(1, s+1)]
        if s not in counts:
            continue
        freq = defaultdict(int)
        for k in range(1, s+1):
            for siblings, number in poly[k]:
                freq[k*width + 32*siblings] += onto[k]*number
        denominator = 1 << (h*s)
        assert sum(freq.values()) == denominator
        assert sum(b*v for b, v in freq.items()) == denominator*tree_mean(i, s)
        result[s] = freq
    return result


def draws_bits(row):
    return sum(h*s for h, s in zip(HEIGHTS, row))


def pmf(row):
    """Full byte histogram as integer counts. Divide by 2^draws_bits(row)."""
    freq = {FIXED: 1}
    for i, s in enumerate(row):
        other = tree_pmfs(i, {s})[s]
        new = defaultdict(int)
        for left, x in freq.items():
            for right, y in other.items():
                new[left+right] += x*y
        freq = new
    assert sum(freq.values()) == 1 << draws_bits(row)
    return freq


def overflow_probabilities(rows):
    """Exact upper tails. Work in bytes, including non-32-byte residues."""
    tables = [tree_pmfs(i, {r[i] for r in rows}) for i in range(4)]
    maxes = [{s: max(f) for s, f in tab.items()} for tab in tables]

    def excess(row):
        return FIXED + sum(tab[s] for tab, s in zip(maxes, row))-BUDGET

    # Index costs by savings from the largest supported outcome. Omit terms
    # which cannot overflow even if all other trees attain their maxima.
    cut = max(map(excess, rows))
    assert cut > 0

    @cache
    def pair(i, a, b):
        freq = defaultdict(int)
        first, second = tables[i][a], tables[i+1][b]
        cap = maxes[i][a]+maxes[i+1][b]
        for left, x in first.items():
            if maxes[i][a]-left >= cut:
                continue
            for right, y in second.items():
                saved = cap-left-right
                if saved < cut:
                    freq[saved] += x*y
        return freq

    @cache
    def cdf(a, b):
        freq = pair(2, a, b)
        return list(accumulate(freq.get(i, 0) for i in range(cut)))

    result = {}
    for row in rows:
        a, b, c, d = row
        last = cdf(c, d)
        delta = excess(row)
        # Overflow is strict, so total savings may be at most delta-1.
        num = sum(x*last[delta-1-j] for j, x in pair(0, a, b).items() if j < delta)
        result[row] = F(num, 1 << draws_bits(row))
        assert 0 <= result[row] <= 1
    return result


def frontier(rows, costs, metric):
    """All nondominated rows for either metric against expected gate trials."""
    return {r for r in rows if not any(
        costs[q] <= costs[r] and metric[q] <= metric[r] and
        (costs[q] < costs[r] or metric[q] < metric[r]) for q in rows)}


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O or PYTHONOPTIMIZE.")
    assert LIMIT == BUDGET == 98304 and FIXED == 4072
    assert tuple(n for n, _, _ in ROWS) == tuple(1 << h for h in HEIGHTS)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pmf", nargs=4, type=int, metavar=("S0", "S1", "S2", "S3"),
                        help="write the complete exact histogram for one feasible row")
    args = parser.parse_args()
    rows, boundary = schedules()
    if args.pmf:
        row = tuple(args.pmf)
        if row not in rows:
            parser.error("choose a schedule from the mean-feasible table")
        print("bytes,count,log2_denominator")
        for b, count in sorted(pmf(row).items()):
            print(b, count, draws_bits(row), sep=",")
        return

    sizes = {r: mean(r) for r in rows}
    costs = {r: work(r) for r in rows}
    risks = overflow_probabilities(rows | boundary)
    assert min(risks[r] for r in boundary) > RISK_CAP
    fast = min(costs.values())
    low_risk = min(costs[r] for r in rows if risks[r] <= RISK_CAP)
    mean_front = frontier(rows, costs, sizes)
    risk_front = frontier(rows, costs, risks)
    print("s0,s1,s2,s3,mean_KiB,trials,p_lower,p_upper,mean_Pareto,risk_Pareto,"
          "fastest_mean96,fastest_risk05,h0,h1,h2,h3")
    for r in sorted(rows, key=sizes.get):
        print(*r, f"{float(sizes[r]/1024):.9f}", f"{float(costs[r]):.6f}",
              display(risks[r], False), display(risks[r], True),
              int(r in mean_front), int(r in risk_front), int(costs[r] == fast),
              int(costs[r] == low_risk and risks[r] <= RISK_CAP),
              *(gate(i, s)[0] for i, s in enumerate(r)), sep=",")
    assert P78 in rows and P79 in rows and fast == costs[(79, 56, 28, 19)]


if __name__ == "__main__":
    main()
