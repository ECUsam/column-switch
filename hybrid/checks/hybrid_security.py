"""Standalone rational certificate for the Hybrid profile, both Bear fields.

Run python -I -B hybrid_security.py, Python 3.11+, standard library only.
Inputs are the manuscript's algebraic lemmas, the external DKT scalar list
theorem, a public ideal permutation and either independent tree/work
oracles or the stated shared ideal compression experiment. This checks
finite hypotheses and costs. It does not prove security of SHA-256.
The setup identifier and profile are fixed before any oracle queries.
"""
from fractions import Fraction as F
from math import ceil, comb, factorial, isqrt, prod
from typing import NamedTuple


class Tail(NamedTuple):
    k: int
    n: int
    Z: int
    L: int
    T: int
    taps: int


HEAD_N, HEAD_K, HEAD_T, HEAD_L = 65536, 16384, 30920, 8999889007802
TAILS = (Tail(2048, 32768, 2283, 2426, 4608, 19),
         Tail(256, 8192, 293, 3754, 640, 15))
DRAWS = (108, 41, 32)
GATES = (8083118338527113, 4047105660233115, 13428962011874402)
K, H, C, V = 2**128, 2**64, 2**256, 2**1344
DELTA = (F(11, 32*K), F(16, K), F(9, 32*K), F(9, 32*K))
E_UP = F(68, 25)


def tower(p, nr, cubic, generator):
    assert p > 2 and all(p % j for j in range(2, isqrt(p)+1))
    assert pow(nr, (p-1)//2, p) == p-1 and (p*p-1) % 3 == 0

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c + nr*b*d) % p, (a*d + b*c) % p)

    y = (1, 0)
    for bit in bin((p*p-1)//3)[2:]:
        y = mul(y, y)
        if bit == "1":
            y = mul(y, cubic)
    assert y != (1, 0) and mul(mul(y, y), y) == (1, 0)
    for n in (HEAD_N, *(row.n for row in TAILS)):
        assert n & (n-1) == 0 and (p-1) % n == 0
        assert pow(pow(generator, (p-1)//n, p), n//2, p) == p-1


def head(p):
    """DKT upper branch, then the two anchor and projection keys."""
    n, k, T, L = HEAD_N, HEAD_K, HEAD_T, HEAD_L
    q, Q = p**2, p**6
    rho, r, a = F(k, n), F(k-1, n), F(T, n)
    assert n >= 2/rho and rho == F(1, 4) and (11-rho)**2 < 9*13
    # The unique positive root lies between rho and a. No clipping.
    curve = lambda x: (8-rho)*x*x - 6*rho*x - rho*(5-4*rho)
    assert rho < a <= (1+rho)/2 and curve(rho) < 0 < curve(a)
    lam = 3*(1-a)/(2*(2-rho))
    assert 0 < lam <= F(1, 2) < a/rho
    rank = lam/2 - lam**2/2 + lam**3/3
    margin = lam*a*a/(2*r) - a*lam**2/2 + r*lam**3/6 - rank
    assert margin > 0
    mult = ceil(4*(2*lam+3)/margin)
    bd, jet = int(lam*mult), ceil(mult*a/r)
    assert (mult, bd, jet) == (6895, 3121, 13014)
    assert p > max(k-1, bd) and mult*margin > 2*lam + 3
    # Independently check the finite local rank and global dimension.
    local = sum((s+1)*(bd+1) - max(2*s-mult+1, 0)*max(s+bd-mult+1, 0)
                for s in range(mult))
    dimension = sum((min(i, bd)+1)*max(mult*T - (k-1)*i, 0) for i in range(jet+1))
    assert (local, dimension) == (50769067986, 3375377454865654)
    assert dimension > n*local
    Bz = max(1, n*local*jet//(dimension-n*local))
    assert Bz == 898795 < p
    assert L == 1 + ceil(4*(k-1)*F(n-k+1, T-k+1)*jet*bd + 2*jet*bd + jet)
    # The weighted head argument uses scalar lists over F_q. It does
    # not invoke the small-list separation inequality on the head.
    assert comb(L, 2) > q
    sigma, m = 1-F(n-T, q), 2**40
    assert 0 < sigma <= 1 and m > n
    J, A = L//sigma, L*q/sigma
    assert J == L
    anc = F(19**2*comb(J, 2), Q**2) + 14**2*A**3/(Q**2*m*(m-1)*(m-n))
    proj = F(2*J+m, Q) + L/(sigma*q**4) + 2*A/Q**2
    assert K*anc < F("6e-13") and K*(anc+proj) < F("0.0000976")
    return anc, proj


def gap(n, W, s, c, b, m, dimension, penalty, lower):
    """Cross-multiply Appendix C entropy gaps, using q > 2^(309/5)."""
    r = s+1
    assert 0 < W <= n and c*m >= 1
    gain = s*W - r*(dimension + penalty + lower) - F(s*b*n, m)
    assert gain > 0
    # q^gain > (c m)^W (e r n / (s W))^(rW) n/delta_0
    rhs = (c*m)**W * (E_UP*r*n/(s*W))**(r*W) * n * 2**160
    assert rhs < 2**int(F(309, 5)*gain)


def tails():
    assert sum(F(1, factorial(i)) for i in range(6)) + F(7, 6*factorial(6)) < E_UP
    params = ((2048, 74, 200, 45, 64, "1.080315", 1136, "1.0366", 1252),
              (2800, 72, 33, 30, 160, "1.084938", 202, "0.0747", 222))
    for row, args in zip(TAILS, params, strict=True):
        k, n, Z, L, T, d = row
        m, v, z, tilt, m1, cap, load, remainder, line = args
        theta, t, c, rho = F(v, 64), F(tilt, 1000), F(cap), F(k-1, n)
        assert 1 <= theta <= 2 and 0 < t < 1 and k < Z < T < n
        assert L == m+6*(m1-1) and comb(L, 2) < 2**61
        assert 2**62*rho**d <= 1
        assert 1 + 2**ceil(62*theta)*rho**d + d*2**62*rho**(d-1) <= c
        # One-dimensional zero bound. Use the actual binomial coefficient.
        assert comb(n, Z) * 2**(Z+160) < 2**int((Z-k)*F(309, 5))
        J = n//z + 1
        assert 2 <= J < m
        assert (E_UP*n*J/(2*z)*(rho+(1-rho)*t)**d)**z * 2**165 < t**k
        assert F(1, 2**165-1) < F(1, 2**164)
        assert ceil(F(n, J) + z*sum(F(1, i) for i in range(2, J+1))) == load
        gap(n, T, 2, c, 6, m, k, (2-theta)*load/3, F(remainder))
        gap(n, 6*T-5*Z, 1, F(72), 1, m1, 2*k+4, 0, line)
    # Deterministic mothers. One zero event, one projection-load event
    # and two entropy events per tail fit the paper's seven-event allowance.
    return len(TAILS) * F(7, 2**160)


def switch(row, Q):
    """Appendix A.3 power bound with the sharpened two-rank sieve."""
    k, n, Z, L, T, _ = row
    R, length = 34, 8*k
    assert 27 <= R <= length and length+R < Q
    c = F(n-Z, T-Z)
    costs = [F(comb(L, 2)*(length+1), Q) + DELTA[0]]
    potential = F(0)
    schedule = ((4, 4, 2**52, 1, 2**60),
                (3, 2, 2**51, 1, 2**60),
                (3, 2, 2**44, 3, 3*2**61))
    for i, (a, degree, step, power, end) in enumerate(schedule):
        J = R+a
        S = [step*v**power//128 for v in range(J)] + [end//128]
        assert step % 128 == end % 128 == 0
        assert S[0] == 0 and all(x < y for x, y in zip(S, S[1:]))
        prob = F(0)
        for j in range(2, J+1):
            if j == J:
                count = (Q*L)**j
            else:
                count = sum(comb(j, d)*(Q*L)**d*(L*n*c**(d-2))**(j-d)
                            for d in range(2, j+1)
                            if S[j] <= max(n+d, c*d)*c**max(j-d-1, 0))
            hit = F(length+1, Q)**max(j-a, 0)
            prob += hit*count/prod(S[j]-v for v in S[:j])
        potential += prob/prod(DELTA[:i+2])
        reserve = DELTA[i+2] if i < 2 else 0
        costs.append(F(S[J]+2+degree*L, Q) + reserve)
    assert 0 < potential < 1
    return potential, max(costs)


def private_setup(p):
    """Appendix G accounting for an extractor completing all setup rows."""
    assert 0 < F(2**31-p, 2**31) < F(1, 16)
    assert (9+32) + (9+1) + (9+4) + 1 <= 168  # tags 0, 12, 14, padding
    overflow = F(0)
    for row in TAILS:
        d = row.taps
        # Three blocks, d unconditional index words, 2d accepted limbs.
        h = 3*168//4 - d
        rejects = h-2*d+1
        assert 1 <= rejects <= h
        overflow += row.n * F(comb(h, rejects), 16**rejects)
    S = 1 + 3*sum(row.n for row in TAILS)
    assert S == 122881 and overflow < F(1, 2**169)
    return S, overflow


def compression_targets(lengths):
    # One conventional IV and one indexed state per vertex, partitioned
    # by tree and level. Precomputation of level seeds is charged to M.
    families = sum(n.bit_length() for n in lengths)
    B = 1 + sum(2*n-1 for n in lengths)
    assert families == 47 and B == 212990 and K*F(B, C) < F(1, 2**110)
    return B


def composition(alpha, beta, xi, setup, S=0, overflow=0, B=0):
    # Uniform upper bounds for 1 <= t <= K, including the cost of
    # additional permutation entries for private setup, if any.
    den = 1-F(K+S-1, V*C)
    assert den > 0
    # The shared compressor charges an additional M*B/C <= (t-D)*B/C.
    a = F(K+1, 2*C)/den + F(B, C)
    b = xi*F(1+H*K, C)
    correction = F(2*S+S*(S+1), 2*C)/den
    assert K*a < F(1, 2)+F(1, 2**92) and K*correction < F(1, 2**95)
    assert K*b < F("1e-14")
    assert beta+a+b < alpha
    fixed = K*(setup+overflow+correction)
    total = fixed + K*max(alpha, beta+a+b)
    assert total < F("0.874000004")
    if not B:
        return total, None
    # In the shared model only, every recognized work second block
    # has a distinct earlier first block. Thus D <= M and N <= R-D.
    # alpha D + (beta+b) N + a R is bounded by
    # (alpha_cap-beta_cap) D + (beta_cap+b+a) R before expectation.
    alpha_cap, beta_cap = F("0.874"), F("0.343750247")
    assert K*alpha <= alpha_cap and K*beta < beta_cap
    sharp = fixed + max(alpha_cap-beta_cap, beta_cap+K*(a+b))
    assert sharp < F("0.843751")
    return total, sharp


def audit(label, p, nr, cubic, generator, setup):
    tower(p, nr, cubic, generator)
    Q = p**6
    assert p**10 > 2**309 and p**2 < 2**62
    anc, proj = head(p)
    assert HEAD_K == 8*TAILS[0].k == 64*TAILS[1].k == 16384
    folds = [switch(row, Q) for row in TAILS]
    assert folds[0][0] < F(1, 2**91) and folds[1][0] < F(1, 2**170)
    beta = max(anc, proj, F(1, Q), F(2, Q), *(fee for _, fee in folds))
    assert K*beta < F("0.343750247")
    lengths = (HEAD_N, *(row.n for row in TAILS))
    thresholds = (HEAD_T, *(row.T for row in TAILS))
    eta = []
    for i, (n, T, s) in enumerate(zip(lengths, thresholds, DRAWS, strict=True)):
        assert s >= 28 and 0 < T < n
        eta.append(F(T-1, n)**s + (F(28, Q) + DELTA[1] if i < 2 else 0))
    assert tuple(F("0.874")*H//(K*x) for x in eta) == GATES
    assert 2**44 <= min(GATES) and max(GATES) < H
    alpha = max(F(g, H)*x for g, x in zip(GATES, eta, strict=True))
    assert K*alpha <= F("0.874")
    B = compression_targets(lengths)
    full, sharp_full = composition(alpha, beta, max(eta), setup, B=B)
    online, sharp_online = composition(alpha, beta, max(eta), setup, *private_setup(p), B=B)
    assert (full, None) == composition(alpha, beta, max(eta), setup)
    assert (online, None) == composition(alpha, beta, max(eta), setup, *private_setup(p))
    print(label, "scaled anchor, projection, alpha, beta, fully charged, indexed")
    print(" ".join(f"{float(x):.13g}" for x in (K*anc, K*proj, K*alpha, K*beta, full, online)))
    print("U (two switches)", *(f"{float(x):.10g}" for x, _ in folds))
    print("Shared compressor, sharpened full and indexed",
          *(f"{float(x):.13g}" for x in (sharp_full, sharp_online)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the certificate")
    setup = tails()
    audit("BabyBear", 2013265921, 11, (2, 0), 31, setup)
    audit("KoalaBear", 2130706433, 3, (1, 1), 3, setup)
    print("PASS Hybrid, separate and shared ideal models, all scaled bounds < 0.874000004")
    print("PASS Shared ideal compressor with D <= M, both setup modes < 0.843751")
