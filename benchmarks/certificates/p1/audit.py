"""Numerical checks for the P1 appendix with the two measured sixfold heads.

Run python3 -B audit.py. Assertions must be enabled. The direct_eaa and raa
kernels receive the first forbidden zero count, one higher than the zero cap.
"""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions for the certificate")

import direct_eaa
import raa
from params import K, auth, budget, fixed, head, pack, tail

PRIMES = (2013265921, 2130706433)
N = 98304
N1, M, MU, ROWS, HEIGHT, R, A, Q1 = 16384, 1024, 32, 96, 32, 226, 1523, 34
PROFILES = (
    # name, taps, parity, zero cap, matches, scalar list, head draws, bytes
    ("EAA", 3, 0, 20799, 45270, 506, 106, 94209),
    ("Taylor-RAA", 1, 2, 29999, 54348, 511, 138, 111041),
)


def sample(n, threshold, draws):
    return F(comb(threshold - 1, draws), comb(n, draws))


def check_tail():
    r = R
    rho, b1 = r + 1, M + r
    a0 = b1 + rho
    assert (a0, b1, ROWS * rho) == (1477, 1250, 21792)
    assert b1 + r - 1 < a0 <= A
    assert M + 5 * MU + r - 1 == 1409 < A
    assert all(b1 + (MU - 1) * d <= MU * (HEIGHT + r) for d in range(r + 1))
    expected = (N1, M, MU, ROWS, HEIGHT, R, A, Q1, 32488)
    assert tail(N1, M, MU)[:-1] == expected
    assert pack(6) == 24 and fixed(11, 12) == 809
    cost = auth(N1, Q1, pack(ROWS)) + pack(b1) + pack(HEIGHT * 6) + pack(M + 5 * MU)
    assert cost == expected[-1]
    return cost


def check_local(p, Z, threshold, L, s0):
    Q = p**6
    assert threshold**2 > N * Z
    assert N * (threshold - Z) // (threshold**2 - N * Z) == L <= 512
    aprime = L / (1 - F(N - threshold, p))
    J, cut = int(aprime), 2**40
    curve = (
        F(20 * comb(J, 2), Q),
        aprime * p / Q + aprime * p**2 / (Q * cut),
        (2 + 2 * aprime * p + cut + 3 * J) / Q,
    )
    assert max(curve) < F(1, 2**140)
    rho, b1 = R + 1, M + R
    z = F(comb(N1, b1 + rho), p**rho * comb(A - rho, b1))
    linkage = F(HEIGHT + R - 1, Q - p**3 - p**2 + p)
    assert z < F(1, 2**145) and linkage < F(1, 2**160)
    gate0 = (sample(N, threshold, s0) + F(1, Q)) / 2**11
    gate1 = sample(N1, A, Q1) / 2**12
    assert max(*curve, z, linkage, F(2, Q), gate0, gate1) < budget
    print("  prime", p, "scaled gate charges", *(f"{float(K*x):.10f}" for x in (gate0, gate1)))


def main():
    assert K == 2**128 and budget == F(49, 100*K)
    tail_cost = check_tail()
    f = direct_eaa.log_factorials(N * 3)
    for name, d, pad, zero, threshold, L, s0, cap in PROFILES:
        if pad:
            bits, boxes, units = raa.certify(6, d, zero + 1, f, pad)
        else:
            bits, boxes, units = direct_eaa.certify(6, d, zero + 1, f)
        assert units < 2**65 and bits >= 145
        assert head(6, d, zero)[3:6] == (threshold, L, s0)
        assert fixed(11, 12) + tail_cost + auth(N, s0, pack(64)) == cap
        print(name, "Z T L s0 s1 cap", zero, threshold, L, s0, Q1, cap)
        print("  boxes", boxes, "charge in units of 2^-210", units, "setup bits", bits)
        for p in PRIMES:
            check_local(p, zero, threshold, L, s0)
    # After division by t, bound setup at t=1 and node collisions at t=K.
    assert F(1, 2**145) + F(K - 1, 2 * 2**256) + budget < F(1, K)
    print("PASS P1, both fields, independent setup and independent node and prefix oracles")
    print("All numerical checks passed.")


if __name__ == "__main__":
    main()
