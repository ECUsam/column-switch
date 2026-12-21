"""Recompute the numerical inequalities for Simple 4/2/2 with 79 or 78 head draws.

All decisions use integers or rational arithmetic. Decimal output is for
display. The inputs are the mathematical bounds in the accompanying paper.
"""

from fractions import Fraction as F
from math import ceil, comb, factorial, gcd, isqrt, prod
from typing import NamedTuple

from heads import L, N, Q_BASE as q, T, paired

Q, K, H, C = q**3, 2**128, 2**64, 2**256
MU = F(1, 2*K)
DELTA = tuple(MU*x for x in (F(11, 16), 32, F(9, 16), F(9, 16)))
LOG_Q = F(65535, 1024)       # strict lower bound
E = F(68, 25)               # strict upper bound on Euler's number
GATES = (80854648116131, 61912810871891, 252768709128434, 1142167875243927)


class Tail(NamedTuple):
    k: int                  # dimension per row
    n: int                  # columns
    zmax: int               # zero bound
    size: int               # strict list bound at threshold 2k
    degree: int             # mother rows mixed per output
    samples: int


TAILS = (
    Tail(4096, 32768, 4470, 2426, 36, 55),
    Tail(512, 16384, 581, 36458, 30, 28),
    Tail(64, 8192, 78, 276944, 26, 19),
)


def constants():
    # Complete factorization of q-1 and a witness of order q-1 (Lucas).
    primes = (2, 3, 5, 17, 257, 65537)
    assert 2**31*prod(primes) == q-1
    assert all(all(p % d for d in range(2, isqrt(p)+1)) for p in primes)
    assert pow(7, q-1, q) == 1
    assert all(gcd(pow(7, (q-1)//p, q)-1, q) == 1 for p in primes)
    assert pow(2, (q-1)//3, q) == 4294967295  # X^3-2 has no root
    assert q**1024 > 2**65535 and q < 2**64
    assert sum(F(1, factorial(i)) for i in range(6)) + F(7, 6*factorial(6)) < E
    assert all(521 % j for j in range(2, 23))
    assert 24*255**2*(255**2+521)**2 < q


def log_up(x):
    """Round log2(x) up to a multiple of 1/1024 without logarithms."""
    x = F(x)**1024
    j = x.numerator.bit_length() - x.denominator.bit_length()
    return F(j if x <= F(2)**j else j+1, 1024)


def entropy_gap(n, W, r, c, b, m, dimension):
    """LHS minus RHS before the projection-load penalty."""
    s = r-1
    assert 0 < W <= n and c*m >= 1
    slope = F(s, r) - log_up(c*m)/(r*LOG_Q) - log_up(E*r*n/(s*W))/LOG_Q
    assert slope > 0
    return (W*slope - dimension - F(s*b*n, r*m)
            - (log_up(n)+160)/(r*LOG_Q))


def union_bound(exponent, count, threshold, rank):
    """Bound q^exponent * binom(count, threshold) * (2/q^rank)^threshold."""
    diff = exponent - rank*threshold
    assert diff < 0 and 0 < threshold <= count
    assert diff*LOG_Q + threshold*log_up(2*E*count/threshold) < -160


def tail_code(row, *, s, m, p, v, z, t, c, rho_bound, load, line, plane,
              expected_j, margins):
    k, n, Z, size, d, _ = row
    j, f = k.bit_length()-1, n//k
    r, threshold = s+1, 2*k
    assert 2**j == k and k*f == n and 2*f <= 256
    assert len({i*i + 521*w for i in range(2*f) for w in (0, 1)}) == 4*f
    assert 0 < k <= Z < threshold <= n and comb(size, 2) < q
    assert s-1 <= F(v, 64) <= s and 0 < t < 1

    # Bound the zero rate of the mother table before rounding for display.
    rho = ((160 + 2*log_up(3) + 8*64 + 8*f*log_up(1+F(1, 2**p))
            + 4*f*(j-2)*log_up(1+F(2, 2**p))) / (8*f*(LOG_Q-p)))
    assert rho < rho_bound and q**(s-1)*rho**d <= 1
    raw = 1 + 2**v*rho**d + sum(comb(d, u)*q**(s-u)*rho**(d-u)
                                  for u in range(1, s))
    assert raw <= c
    J = n//z+1
    assert J == expected_j < m
    base = E*n*J/(2*z)*(rho+(1-rho)*t)**d
    assert (base.numerator**z << 165)*t.denominator**k < base.denominator**z*t.numerator**k
    assert F(1, 2**165-1) < F(1, 2**164)
    B = F(n, m) + z*sum(F(1, i) for i in range(2, J+1)) + n*(F(1, J)-F(1, m))
    assert ceil(B) == load

    # Dispersed messages, line clusters and (if s=3) plane clusters.
    b1, m1, U1 = line
    assert (s == 3) == bool(plane)
    b = plane[0] if plane else b1
    gaps = [entropy_gap(n, threshold, r, c, b, m, k) - (s-F(v, 64))*load/r]
    union_bound(k, n, Z, 1)
    assert U1 == b1*threshold - (b1-1)*Z
    gaps.append(entropy_gap(n, U1, 2, 2*b1*b1, 1, m1, 2*k+b1-2))
    budget = m + b1*(m1-1)
    if plane:
        b2, m2, Z2, rank_sum, U2 = plane
        assert b2 >= b1 and b2-1 >= 2*(b1-2) and rank_sum >= 2*Z2
        union_bound(2*k, n, Z2, 2)
        union_bound(2*(k+b2-1), n*comb(b2, 2), rank_sum, 1)
        assert U2 == b2*threshold - (b2-1)*Z2 - (b1-2)*(rank_sum-2*Z2)
        gaps.append(entropy_gap(n, U2, 2, 2*b2*b2, 1, m2, 3*k+2*(b2-3)))
        budget += b2*(m2-1)
    assert size == budget and len(gaps) == len(margins)
    assert all(g > lower > 0 for g, lower in zip(gaps, margins))
    print(f"tail k={k}: Z <= {Z}, list < {size}, entropy margins",
          *(f"{float(g):.5f}" for g in gaps))


def tail_codes():
    tail_code(TAILS[0], s=2, m=2048, p=6, v=85, z=242, t=F("0.203"), c=F("1.21"),
              rho_bound=F("0.186152"), load=1329, line=(6, 64, 26802), plane=None,
              expected_j=136, margins=(F("5.93"), 1253))
    tail_code(TAILS[1], s=3, m=32768, p=7, v=135, z=29, t=F("0.072"), c=F("65.23"),
              rho_bound=F("0.047856"), load=201, line=(7, 256, 3682),
              plane=(15, 128, 545, 1318, 6590), expected_j=565, margins=(F("27.07"), 93, 468))
    tail_code(TAILS[2], s=3, m=262144, p=9, v=164, z=5, t=F("0.012"), c=F("1.47"),
              rho_bound=F("0.012255"), load=40, line=(10, 512, 578),
              plane=(38, 256, 71, 278, 1149), expected_j=1639, margins=(F("1.06"), 11, 25))
    return F(24, 2**160)


def projection():
    sigma = 1 - F(N-T, q)
    assert (L+1)*(N-T) < q and L//sigma == L
    A, m = L*q/sigma, (q-1)//3
    assert m > N
    anc = F(20*comb(L, 2), Q) + 15*A**3/(Q*m*(m-1)*(m-N))
    proj = F(2*L+m, Q) + L/(sigma*q**4) + 2*A/Q**2
    assert K*anc < F("0.233777868") and K*proj < F("0.333333334")
    print(f"scaled anchor {float(K*anc):.11f}, projection {float(K*proj):.11f}")
    return max(anc, proj)


def folds(row, limit):
    """Exact ordinary/augmented witness counts and conditional prefix fees."""
    k, n, Z, size, _, _ = row
    ratio = F(n-Z, 2*k-Z)
    separation = F(comb(size, 2)*(8*k+1), Q)
    fees = [separation + DELTA[0]]
    schedules = ((4, 4, 1, 2**52, 2**60),
                 (3, 2, 1, 2**51, 2**60),
                 (3, 2, 3, 2**44, 3*2**61))
    V0 = F(0)
    for i, (a, degree, power, scale, endpoint) in enumerate(schedules):
        J = 27+a
        S = [scale*v**power for v in range(J)] + [endpoint]
        assert S[0] == 0 and all(x < y for x, y in zip(S, S[1:]))
        probability = F(0)
        for j in range(2, J+1):
            if j == J:
                count = (Q*size)**J
            else:
                count = sum(comb(j, d)*(Q*size)**d*(size*n*ratio**(d-2))**(j-d)
                            for d in range(2, j+1)
                            if S[j] <= (n+1)*d*ratio**max(0, j-d-1))
            r = max(0, j-a)
            hit = F(prod(8*k+h for h in range(1, r+1)), Q**r)
            probability += count*hit/prod(S[j]-S[v] for v in range(j))
        V0 += probability/prod(DELTA[:i+2])
        reserve = DELTA[i+2] if i < 2 else 0
        fees.append(F(endpoint+2+degree*size, Q) + reserve)
    assert V0 < limit < 1
    print(f"folds k={k}: V0 {float(V0):.10g}, scaled max fee {float(K*max(fees)):.11f}")
    return max(fees)


def merkle_bytes(n, samples, width):
    def occupied(nodes):
        return nodes*(1-F(nodes-1, nodes)**samples)

    assert 2**(n.bit_length()-1) == n
    siblings = sum(2*occupied(2**(i-1))-occupied(2**i) for i in range(1, n.bit_length()))
    return width*occupied(n) + 32*siblings


def composition(pset, draws):
    # Ordinary keys include the final batching and terminal quadratic checks.
    limits = (F("2.320e-14"), F("0.002109"), F("0.430185"))
    fees = [folds(row, cap) for row, cap in zip(TAILS, limits)]
    beta = max(projection(), *fees, F(1, Q), F(2, Q))
    assert K*beta < F("0.375000001")
    rows = [(N, T, draws)] + [(r.n, 2*r.k, r.samples) for r in TAILS]
    rates = []
    for i, (n, threshold, samples) in enumerate(rows):
        assert i == 3 or samples >= 28
        rate = F(threshold-1, n)**samples
        rates.append(rate + (F(28, Q)+DELTA[1] if i < 3 else 0))
    target = F("0.874")
    gates = tuple(target*H//(K*x) for x in rates)
    expected = GATES if draws == 79 else (30694920175042, *GATES[1:])
    assert gates == expected and min(gates) >= 2**44 and max(gates) < H
    alpha = max(x*h/H for x, h in zip(rates, gates))
    xi = max(rates)
    assert K*alpha <= target
    a = F(K+1, 2*C)/(1-F(K-1, 2**1600))
    b = xi*F(1+H*K, C)
    # Round beta up to the decimal used by the manuscript.
    scaled = K*(pset + max(alpha, F("0.375000001")/K + a + b))
    assert scaled < F("0.875020")
    print("gates:", *gates)
    print(f"scaled setup {float(K*pset):.12g}, alpha {float(K*alpha):.12g}, "
          f"beta {float(K*beta):.12g}, total coefficient {float(scaled):.12g}")

    # Commitment plus opening. Count repeated leaf positions only once.
    fixed = 4*32 + 4*8 + 24*(1+62+3*8+64+12)
    assert fixed == 4072
    wire = fixed + sum(merkle_bytes(n, s, 256 if i == 0 else 192)
                       for i, (n, _, s) in enumerate(rows))
    trials = sum(F(H, h) for h in gates)
    if draws == 79:
        assert F("95.8573145") < wire/1024 < F("95.8573146")
        assert F("615223.49999") < trials < F("615223.50000")
    else:
        assert F("95.3144665") < wire/1024 < F("95.3144667")
        assert F("988047.09947") < trials < F("988047.09948")
    print(f"expected total {float(wire/1024):.9f} KiB, uncapped trials {float(trials):.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O or PYTHONOPTIMIZE.")
    constants()
    setup = paired() + tail_codes()
    assert setup == F(10, 2**147) + F(24, 2**160)
    for draws in (79,):
        composition(setup, draws)
    print("PASS: finite inequalities for p79.")
