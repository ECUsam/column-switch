"""Recheck all three indexed-v1 profiles, including private setup completion."""
from math import comb
from fractions import Fraction as F

from check import (C, H, K, Q, TAILS, DELTA, N, T, GATES, constants,
                   folds, low512, projection, tail_codes)
from compact_wire import work, FIXED
from check import merkle_bytes
def mean(draws):
    # All eight symbols per terminal leaf in the full codec.
    return FIXED+sum(merkle_bytes(n,s,256 if i==0 else 192) for i,(n,s) in enumerate(zip([262144,32768,16384,8192],draws)))


def setup():
    main = (24575+24576+4095+4096) + sum(r.n-4*(r.n//r.k) for r in TAILS)
    pages, rest = divmod(N-4096, 21)
    assert rest == 0 and main == 114014 and pages == 12288
    pairs = sum(r.n*r.degree for r in TAILS)
    words = main + 21*pages + pairs
    assert pairs == 1884160 and words == 2256222
    assert 8*words + 2*pairs == 21818096
    blocks = lambda k: (k+167)//168
    cold = 1 + blocks(8*main)
    tails = tuple(blocks(10*r.degree) for r in TAILS)
    total = cold + pages + sum(r.n*x for r,x in zip(TAILS,tails))
    assert total == 165175 and tails == (3, 2, 2)
    assert F(comb(words+23,24),2**768) < F(1,2**240)
    return total+23, cold, tails


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O.")
    constants()
    pset = low512() + tail_codes()
    assert pset == F(1,2**168)+F(1,2**147)+F(24,2**160)
    caps = (F("2.320e-14"), F("0.002109"), F("0.430185"))
    beta = max(projection(), F(2,Q), *(folds(r,b) for r,b in zip(TAILS,caps)))
    assert K*beta < F("0.375000001")
    S,cold,tails = setup()
    den = 1-F(K+S-1,2**1600)
    a = F(K+1,2*C)/den
    extra = F(2*S+S*(S+1),2*C)/den
    assert K*extra < F(1,2**93)
    for draws,expected,limit in (
            ((79,55,28,19),GATES,6164),
            ((79,56,28,19),(GATES[0],247635824470756,*GATES[2:]),6167),
            ((78,55,28,19),(30694920175042,*GATES[1:]),6158)):
        assert cold+6*draws[0]+sum(x*y for x,y in zip(tails,draws[1:])) == limit
        rows = [(N,T)] + [(r.n,2*r.k) for r in TAILS]
        eta = [F(t-1,n)**s + (F(28,Q)+DELTA[1] if i<3 else 0)
               for i,((n,t),s) in enumerate(zip(rows,draws))]
        gates = tuple(F(874,1000)*H//(K*x) for x in eta)
        assert gates == expected
        alpha = max(h*x/H for h,x in zip(gates,eta))
        b = max(eta)*F(1+H*K,C)
        scaled = K*(pset+F(1,2**240)+extra+max(alpha,F("0.375000001")/K+b+a))
        assert scaled < F("0.875002")
        print(draws, f"setup <= {limit} (no rejection), coefficient <= {float(scaled):.14f}, "
              f"mean {float(mean(draws)/1024):.9f} KiB, trials {float(work(draws)):.6f}")
    print("PASS: indexed-v1 numerical inequalities under the stated model.")


if __name__ == "__main__":
    main()
