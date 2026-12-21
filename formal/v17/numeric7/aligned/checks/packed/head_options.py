"""Check shared paired-slope head certificates for two 31-bit fields.

Run python -B head_options.py alongside candidate31.py. Use --fast512 to
check just the fixed gates and matching draw schedule. All decisions use
integer or rational arithmetic, with float conversions only for reporting.
This is an ideal-model parameter check. See HEAD.md for the derivation.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, isqrt

import candidate31 as c

PRIMES = (c.FIELDS["BabyBear"], c.FIELDS["KoalaBear"])
BUDGETS = (88, 89, 90)
# (seed dimension, weight in units of 2^47, zero cap, agreement threshold)
CERTS = ((32, 439, 38846, 100945), (128, 533, 37490, 99168),
         (256, 606, 37171, 98746), (512, 706, 36929, 98424))
A = F(874, 1000)
FAST512_DRAWS = (83, 58, 30, 21)
FAST512_GATES = (7611029118408539, 3948581153541897, 60930215699414710,
                 42407328622253156)


def head(p, b, h, Z, T):
    q, Q, m = p*p, p**6, 8*b
    r, W = c.N//m, h << 47
    d = r.bit_length()-1
    assert d > 0 and c.N == (m << d) and m == 1 << (m.bit_length()-1)
    assert (p-1) % m == 0 and W > 1
    root = pow(c.tower(p), (p-1)//m, p)
    assert pow(root, m, p) == 1 and pow(root, m//2, p) == p-1
    # Expected moment to the power 2/r, with the first paired layer
    # analyzed directly. Round the bound upwards before exponentiating.
    # Keep an unreduced numerator and denominator to avoid a large gcd.
    num = (q+1)*(q+2*(W-1))**(m*d)*(q*q+W*W-1)**m
    den = (q-1)*q**(m*d+2*m-2*b)
    shift = num.bit_length()-den.bit_length()-64
    assert shift > 0
    top = 1+(num-1)//(den << shift)
    assert (top**(r//2) << ((165+shift)*(r//2))) < (q-1)*W**(Z+1)
    assert 0 < Z < T < c.N and T*T > c.N*Z
    L = 1+c.N*(T-Z)//(T*T-c.N*Z)
    assert L <= 2500 and comb(L, 2) < q
    prev = T-1
    assert prev**2 <= c.N*Z or c.N*(prev-Z)//(prev**2-c.N*Z) >= 2500
    return c.projection(q, Q, L, Z, T, 7*2**53)


def joint(p, beta, T, ss, gates):
    Q = p**6
    rates = c.rates_for(Q, ss, T)
    assert len(gates) == 4 and 2**44 <= min(gates) and max(gates) < c.H
    alpha = max(r*h/c.H for r, h in zip(rates, gates))
    assert c.K*alpha <= A
    pset = F(1, 2**165) + F(24, 2**160)
    a = F(c.K+1, 2*c.C)/(1-F(c.K-1, 2**1600))
    b = max(rates)*F(1+c.H*c.K, c.C)
    scaled = c.K*(pset + max(alpha, beta+a+b))
    assert scaled < F(875020, 10**6)
    return scaled


@lru_cache(None)
def options(i, T):
    n, width = c.LENGTHS[i], c.WIDTHS[i]
    rows = []
    # A gate is the full floor prescribed by candidate31, without clamping.
    for s in range(28 if i < 3 else 1, 150):
        fee = F(28, min(PRIMES)**6)+c.DELTA[1] if i < 3 else 0
        rate = F(T-1, n)**s + fee
        gate = A*c.H//(c.K*rate)
        if gate >= c.H:
            assert i == 3
            break
        if gate >= 2**44:
            rows.append((s, c.merkle_bytes(n, s, width), F(c.H, gate), gate))
    assert rows and (i < 3 or gate >= c.H)
    return rows


def best_schedules(T):
    # Expected bytes are increasing in each draw count because widths
    # exceed 32 B and each parent occupancy is increasing.
    choices = [options(i, t) for i, t in enumerate((T, *(r[4] for r in c.TAILS)))]
    minimum = sum(v[0][1] for v in choices) + c.FIXED_BYTES
    for i, rows in enumerate(choices):
        limit = max(BUDGETS)*1024-minimum+rows[0][1]
        assert i == 3 or rows[-1][1] > limit
        choices[i] = [row for row in rows if row[1] <= limit]
    winners = {}
    for rows in product(*choices):
        ss, wires, work, gates = zip(*rows)
        wire = c.FIXED_BYTES + sum(wires)
        if wire > max(BUDGETS)*1024:
            continue
        candidate = (sum(work), wire, ss, gates)
        for cap in BUDGETS:
            if wire <= cap*1024 and (cap not in winners or candidate < winners[cap]):
                winners[cap] = candidate
    assert len(winners) == len(BUDGETS)
    return winners


@lru_cache(None)
def tail_bounds():
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE")
    c.check_tails()
    tails = {}
    for p in PRIMES:
        assert all(p % i for i in range(2, isqrt(p)+1))
        assert p**10 > 2**309 and p*p < c.Q_UP
        tails[p] = max(F(2, p**6), *(c.folds(row, p**6) for row in c.TAILS))
    return tails


def check_fast512():
    """Verify both fields and return exact charges and expected wire sizes."""
    tails = tail_bounds()
    b, h, Z, T = CERTS[-1]
    assert b == 512 and (Z, T) == (36929, 98424)
    assert 1+c.N*(T-Z)//(T*T-c.N*Z) == 2455
    ss, gates = FAST512_DRAWS, FAST512_GATES
    assert c.PROFILES["fast"] == ((78, 58, 30, 21), gates)
    scaled = {}
    for p in PRIMES:
        beta = max(head(p, b, h, Z, T), tails[p])
        scaled[p] = joint(p, beta, T, ss, gates)
        cap = A*c.H//(c.K*c.rates_for(p**6, ss, T)[0])
        assert cap == 9621017739413277 and gates[0] < cap
    mean = c.FIXED_BYTES + sum(c.merkle_bytes(n, s, w)
                              for n, s, w in zip(c.LENGTHS, ss, c.WIDTHS))
    worst = c.FIXED_BYTES + sum(c.worst_tree_bytes(n, s, w)
                               for n, s, w in zip(c.LENGTHS, ss, c.WIDTHS))
    trials = sum(F(c.H, g) for g in gates)
    assert F("7833.167325") < trials < F("7833.167326")
    assert F("89.605338") < mean/1024 < F("89.605339") and worst == 96768
    print(f"  fixed Fast gates, draws={ss}, mean={float(mean/1024):.9f} KiB,"
          f" worst={worst/1024:.3f} KiB, trials={float(trials):.6f},"
          f" scaled={float(max(scaled.values())):.10f}")
    print("  gates:", *gates)
    return dict(scaled=scaled, mean_bytes=mean, worst_bytes=worst, trials=trials)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast512", action="store_true")
    args = parser.parse_args()
    check_fast512()
    if args.fast512:
        print("PASS: fixed Fast gates for the 512-column head")
        return
    tails = tail_bounds()
    for cert in CERTS:
        b, h, Z, T = cert
        print(f"seed={b}, m={8*b}, W={h}*2^47")
        beta = {p: max(tails[p], head(p, *cert)) for p in PRIMES}
        for cap, (work, wire, ss, gates) in best_schedules(T).items():
            scaled = max(joint(p, beta[p], T, ss, gates) for p in PRIMES)
            worst = c.FIXED_BYTES + sum(c.worst_tree_bytes(n, s, w)
                                         for n, s, w in zip(c.LENGTHS, ss, c.WIDTHS))
            print(f"  budget={cap} KiB, draws={ss}, mean={float(wire/1024):.6f} KiB,"
                  f" worst={worst/1024:.6f} KiB, trials={float(work):.3f},"
                  f" scaled={float(scaled):.10f}")
            print("  gates:", *gates)
    print("PASS: conditional inequalities and discrete schedule search only")


if __name__ == "__main__":
    main()
