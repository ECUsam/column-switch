"""Exact witness and weighted prefix bounds in Appendix A.3--A.4.

Run python check_prefix.py for CSV on stdout. No external packages,
paper archive, imports of other checkers or floating-point arithmetic.
The list and zero caps are inputs. This checks their use in the prefix
sum, not the code certificates or the probabilistic lemmas themselves.
Unprefixed columns use the printed two-ranks bound. Columns beginning
with new_ substitute max(n+d, c*d) for (n+1)*d in the intermediate
rank test. TwoRanks.sharpened verifies this stronger rank lemma.
Counts of (fold,j,d) triples exclude the direct endpoint j=J.
"""
import csv
from fractions import Fraction as F
from functools import lru_cache
from math import comb, prod
import sys
from pathlib import Path
import re
from typing import NamedTuple


class Tail(NamedTuple):
    k: int
    n: int
    Z: int
    T: int
    L: int
    R: int


# Revised paper, Appendices C, D and E. The two Goldilocks variants
# share the same tails, as do the two packed four-table constructions.
GOLD = (Tail(4096, 32768, 4470, 8192, 2426, 27),
        Tail(512, 16384, 581, 1024, 36458, 27),
        Tail(64, 8192, 78, 128, 276944, 27))
MIXED = (Tail(4096, 32768, 4486, 8192, 2426, 34),
         Tail(512, 16384, 585, 1024, 36458, 34),
         Tail(64, 8192, 79, 160, 3754, 27))
SWIFT = (Tail(2048, 32768, 2432, 8932, 2530, 34),
         Tail(256, 8192, 304, 1580, 2530, 34))
DENSE = (Tail(2048, 32768, 2432, 7800, 2530, 34),
         Tail(256, 8192, 304, 1362, 2530, 34))

# Appendix B's four-table controls. For the timing controls ShortRS and
# WideRS use aligned/checks/tensor/wide_cert.py, base code 0 throughout.
# Their first tail takes 58 draws and has L=6146, unlike base -1.
PURE = (Tail(4096, 32768, 4095, 11589, 2426, 34),
        Tail(512, 16384, 511, 2894, 36458, 34),
        Tail(64, 8192, 63, 720, 3754, 27))
PARITY = (Tail(4096, 131072, 4095, 23190, 2426, 34),
          Tail(512, 32768, 511, 4093, 36458, 34), PURE[2])
EXACT = (PARITY[0], Tail(512, 65536, 511, 5788, 36458, 34),
         Tail(64, 32768, 63, 1441, 3754, 27))
SHORT = (Tail(2048, 32768, 2047, 8192, 6146, 34),
         Tail(256, 8192, 255, 1447, 2530, 34))
WIDE = (SHORT[0], Tail(256, 16384, 255, 2047, 2530, 34))
BEARS = (("Fast", MIXED), ("Block", MIXED), ("Swift", SWIFT), ("Dense16", DENSE),
         ("Pure", PURE), ("Parity", PARITY), ("Exact", EXACT),
         ("ShortRS", SHORT), ("WideRS", WIDE))
FIELDS = (("Goldilocks", 2**64-2**32+1, 3, (("p79", GOLD), ("Indexed", GOLD))),
          ("BabyBear", 2013265921, 6, BEARS), ("KoalaBear", 2130706433, 6, BEARS))
DELTA = tuple(F(v, 2**129) for v in (F(11, 16), 32, F(9, 16), F(9, 16)))
SCALE = 10**24


def check(test, message):
    if not test:
        raise ValueError(message)


def witnesses(t, Q, s, j, c, stronger):
    """N_j and number of accepted ranks. The endpoint has no rank test."""
    if j == len(s) - 1:
        return (Q*t.L)**j, 0
    # Factor out the common list multiplier L^j before summing over d.
    total = F(0)
    count = 0
    for d in range(2, j+1):
        old = (t.n+1)*d
        new = max(t.n+d, c*d)
        check(new <= old, ("rank prefix", t, j, d))
        if (new if stronger else old)*c**max(j-d-1, 0) >= s[j]:
            count += 1
            total += (comb(j, d) * Q**d * t.n**(j-d) * c**((d-2)*(j-d)))
    return t.L**j * total, count


@lru_cache(maxsize=None)
def probabilities(t, Q, packed, stronger):
    """Compute p_i by exact rational arithmetic, including F_0=1."""
    check(0 <= t.Z < t.T <= t.n and 1 <= t.R <= 8*t.k < Q, t)
    c = F(t.n - t.Z, t.T - t.Z)
    factor = F(1) if not packed else F(5, 512) if t.k == 64 else F(1, 128)
    direction = [F(1)]
    for r in range(1, t.R+1):
        direction.append(direction[-1] * F(8*t.k + r, Q))
    result, counts = [], []
    for a, step, power, end in ((4, 2**52, 1, 2**60),
                                (3, 2**51, 1, 2**60),
                                (3, 2**44, 3, 3*2**61)):
        J = t.R + a
        step, end = step*factor, end*factor
        check(step.denominator == end.denominator == 1, "fractional threshold")
        s = [int(step)*v**power for v in range(J)] + [int(end)]
        check(s[0] == 0 and all(x < y for x, y in zip(s, s[1:])), "threshold order")
        prob = F(0)
        count = 0
        for j in range(2, J+1):
            denom = prod(s[j] - u for u in s[:j])
            total, terms = witnesses(t, Q, s, j, c, stronger)
            prob += direction[max(0, j-a)] * total / denom
            count += terms
        check(0 < prob < 1, ("invalid p_i", t, a, step))
        result.append(prob)
        counts.append(count)
    return tuple(result), tuple(counts)


def ceiling(x):
    return -(-x.numerator // x.denominator)


def scientific(x, digits=14):
    """Round a positive rational up to the requested significant figures."""
    n, d, exponent = x.numerator, x.denominator, 0
    check(n > 0, "positive display value required")
    while n < d:
        n *= 10
        exponent -= 1
    while n >= 10*d:
        d *= 10
        exponent += 1
    significand = -(-(n * 10**(digits-1)) // d)
    if significand == 10**digits:
        significand //= 10
        exponent += 1
    m = str(significand)
    text = f"{m[0]}.{m[1:]}e{exponent:+d}"
    check(F(text) >= x, "display underflow")
    return text


def limit(tails, i, upper):
    """Check strict paper limits without approximating irrational powers."""
    if tails == GOLD:
        label = ("2.320e-14", "0.002109", "0.430185")[i]
        check(upper < F(label), ("Goldilocks limit", i))
        return label
    if tails == MIXED:
        label = ("57.8", "15.05", "5.22")[i]
        exponent = F(label)
        check(upper**exponent.denominator * 2**exponent.numerator < 1,
              ("packed limit", i))
        return "2^-" + label
    # The RS controls are outside Theorem 5.1. Check feasibility only.
    check(upper < 1, ("prefix feasibility", tails, i))
    return "1"


def rows():
    for field, prime, degree, profiles in FIELDS:
        for name, tails in profiles:
            for i, tail in enumerate(tails):
                if name in {"Pure", "Parity", "Exact", "ShortRS", "WideRS"}:
                    k, n, Z, T, L, _ = tail
                    check(Z == k-1 and L*(T*T-n*Z) > n*(T-Z), (name, i, "RS"))
                def evaluate(stronger):
                    p, counts = probabilities(tail, prime**degree, degree == 6, stronger)
                    w = tuple(x / prod(DELTA[:j+2]) for j, x in enumerate(p))
                    units = [ceiling(x*SCALE) for x in w]
                    total = sum(w)
                    rounded = F(sum(units), SCALE)
                    check(0 < total <= rounded < 1, (field, name, i))
                    # Also check that both upper displays retain the strict bound.
                    display = scientific(total)
                    label = limit(tails, i, max(rounded, F(display)))
                    columns = (*map(scientific, p), *units, sum(units), display,
                               label, *counts, sum(counts))
                    return columns, p, counts, total

                old, p, counts, total = evaluate(False)
                new, p2, counts2, total2 = evaluate(True)
                for a, b, j, k in zip(p, p2, counts, counts2):
                    check(k <= j and b <= a and (k < j) == (b < a), (field, name, i))
                removed = sum(counts) - sum(counts2)
                check(total2 <= total and (removed > 0) == (total2 < total),
                      (field, name, i, "monotonicity"))
                decrease = scientific(total-total2) if removed else "0"
                yield (field, name, i+1, prime, degree, *tail, *old, *new,
                       removed, int(total2 < total), decrease)


if __name__ == "__main__":
    data = list(rows())
    check(len(data) == 52 and probabilities.cache_info().currsize == 2*37, "coverage")
    metrics = ("p1_ceil", "p2_ceil", "p3_ceil",
               "w1_x1e24_ceil", "w2_x1e24_ceil", "w3_x1e24_ceil",
               "sum_ceil_x1e24", "V0_bound_ceil", "strict_limit",
               "terms1", "terms2", "terms3", "terms")
    names = ("field", "profile", "tail", "prime", "extension_degree",
             "k", "n", "Z", "T", "L", "R", *metrics,
             *("new_"+x for x in metrics),
             "removed_terms", "strictly_improved", "V0_decrease_ceil")
    by_tail = {}
    used = set()
    for values in data:
        row = dict(zip(names, values, strict=True))
        for version in ("", "new_"):
            used.add(tuple(row[version+f"w{i}_x1e24_ceil"] for i in (1,2,3)))
        key = tuple(row[i] for i in ("field","k","n","Z","T","L","R"))
        by_tail[key] = row
    lean = Path(__file__).with_name("PrefixBudget.lean").read_text(encoding="utf8")
    section = lean.split("def caps : List Caps := [",1)[1].split("]",1)[0]
    exported = {tuple(map(int,w)) for w in re.findall(r"\((\d+), (\d+), (\d+)\)",section)}
    upper = int(re.search(r"def ceiling : ℕ := (\d+)",lean)[1])
    check(used==exported and max(map(sum,used))==upper, "Lean integer bridge")
    check(len(by_tail)==37 and all(t["strictly_improved"] for t in by_tail.values()),
          "deduplicated profile count")
    check(sum(t["terms"] for t in by_tail.values())==27546 and
          sum(t["new_terms"] for t in by_tail.values())==24990, "rank counts")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(names)
    out.writerows(data)
