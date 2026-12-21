"""Two switches, 32 interleaves and 14 low bits. Run python -B wide_cert.py.

Conditional on the single-profile ideal setup and work model of the composition appendix.
The 64 x 16384 prime matrix uses the same adjacent-row trace pairing.
The anchor has 5 high bits and 14 low bits. Parent separation degree is
still 19. We retain 20 and the old low-degree bound 15 conservatively.
Use independent setup slopes in F_(p^2). Each systematic Cauchy matrix
has all b-row minors nonzero by the Cauchy identity. For its paired
layers the conditional concavity argument of the code appendices works at any
dyadic k/b >= 2. The two switches have input lengths 16384 and 2048.
They retain all 34 direction seeds and reuse the first 27 as before.
After the second switch send the 256 remaining extension symbols before
the terminal gate. Reconstruct full authenticated columns using seven
differences, bind the reconstructed terminal frame and run eight scalar
quadratic rounds. Both old folds and the final terminal reduction keep
their original per-reveal charges. There are three work gates, using
the first three thresholds of Fast (not the fourth). Each stage root,
the anchor, setup, statement and opening need the new configuration ID.
Tree leaf inputs with the existing 30-byte address have lengths 286/222.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import candidate31 as c
import moment as m

DIMS = (16384, 2048, 256)
WIDTHS = (32 * 8, 8 * 24, 7 * 24)
GATES = c.PROFILES['fast'][1][:3]
FIXED = 3 * 32 + 3 * 8 + 24 * (1 + 3 * 32 + 2 * 8 + 256 + 8 * 2)
# n -> b -> (weight, zero cap, T, strict list cap, draws).
# b=0 denotes RS. A distinct key -1 is the conservative RS choice at n1.
ROWS = {
    65536: {
        0: (0, 16383, 32774, 2530, 117),
        8: (127544755627100640, 21355, 37416, 2530, 145),
        16: (130224742065630544, 19818, 36045, 2530, 136),
        32: (139571422711576480, 19022, 35314, 2530, 132),
    },
    32768: {
        -1: (0, 2047, 8195, 2530, 59),
        0: (0, 2047, 8192, 6146, 58),
        8: (43256941856745144, 2745, 9489, 2530, 65),
        16: (46041399096438208, 2544, 9135, 2530, 63),
        32: (51441463029300336, 2439, 8945, 2530, 62),
    },
    16384: {
        0: (0, 255, 2047, 2530, 40),
        8: (17446427838947060, 351, 2401, 2530, 44),
        16: (20180076932666324, 325, 2311, 2530, 43),
        32: (25720731514650168, 310, 2257, 2530, 42),
    },
    8192: {
        0: (0, 255, 1447, 2530, 48),
        8: (34651833118084224, 345, 1683, 2530, 53),
        16: (40081365918345928, 319, 1618, 2530, 52),
        32: (51086130888699912, 304, 1580, 2530, 51),
    },
}

def paired(k, n, b, q, w, z):
    r = k // b
    d = r.bit_length() - 1
    u = n // r
    assert k == r * b and r == 1 << d and d >= 1 and n == u * r
    assert b < u and (u + b)**2 < q and w > 1
    B = m.log_up(F(q+1, q-1)) + 2*b*m.log_up(q)
    B += u*d*m.log_up(1 + F(2*(w-1), q)) + u*m.log_up(1 + F(w*w-1, q*q))
    assert F(r, 2)*(B+165) + m.log_up(F(1, q-1)) + (z+1)*m.log_up(F(1, w)) < 0

@lru_cache(None)
def check_row(p, stage, n, b):
    q, Q = p*p, p**6
    k = DIMS[stage]
    w, z, t, L, s = ROWS[n][b]
    if b > 0:
        paired(k, n, b, q, w, z)
    else:
        assert w == 0 and z == k-1 and (p-1) % n == 0
        root = pow(c.tower(p), (p-1)//n, p)
        assert pow(root, n//2, p) == p-1 and pow(root, n, p) == 1
    assert 0 < z < t < n and L*(t*t-n*z) > n*(t-z) and comb(L, 2) < q
    if stage == 0:
        before = c.N
        try:
            c.N = n
            beta = c.projection(q, Q, L, z, t, 7 * 2**53)
        finally:
            c.N = before
    else:
        beta = c.folds((k, n, z, L, t, 34), Q)
    assert s >= 28
    eta = F(t-1, n)**s + (F(28, Q)+c.DELTA[1] if stage < 2 else 0)
    return s, beta, eta

def audit(p, bases=(16,16,16), n2=16384):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ns = (65536, 32768, n2)
    assert len(bases) == 3 and n2 in (8192, 16384) and p in m.P
    assert 32*2*DIMS[0] == 1 << 20 and DIMS[0] == 8*DIMS[1] == 64*DIMS[2]
    assert FIXED == 9360
    rows = [check_row(p, i, n, b) for i, (n,b) in enumerate(zip(ns,bases))]
    draws, fees, rates = zip(*rows)
    alpha = max(h*eta/c.H for h,eta in zip(GATES,rates))
    assert c.K*alpha <= F('0.874')
    beta = max(F(2, p**6), *fees)
    address = F(c.K+1,2*c.C)/(1-F(c.K-1,2**1600))
    terminal = max(rates)*F(1+c.H*c.K,c.C)
    setup = F(sum(b > 0 for b in bases), 2**165)
    scaled = c.K*(setup + max(alpha, beta+address+terminal))
    assert scaled < F('0.875020')
    mean, cap = [FIXED + sum(f(*row) for row in zip(ns,draws,WIDTHS))
                 for f in (c.merkle_bytes, c.worst_tree_bytes)]
    return draws, scaled, mean, cap

def verify():
    for p in m.P:
        for bases in [(16,16,16), (8,16,16), (8,8,8), (16,8,8), (32,32,32),
                      (0,0,0), (0,-1,0), (32,16,16), (16,32,16), (16,16,32)]:
            for n2 in (16384,8192):
                s, budget, mean, cap = audit(p, bases, n2)
                print(p, bases, n2, s, 'scaled', round(float(budget),9),
                      'mean KiB', round(float(mean/1024),6), 'cap B', cap)
                if bases == (16,16,16) and n2 == 16384:
                    # Compare the ideal means exactly, not after rounding.
                    jet = c.FIXED_BYTES + sum(c.merkle_bytes(*row) for row in
                        zip((131072,32768,8192,4096),(117,78,60,40),c.WIDTHS))
                    assert mean < jet and cap < 133304
    print('PASS two switches on both fields')

if __name__ == '__main__':
    verify()
