"""Small exact regression checks for Appendix G, independent of heads.py.

Run with Python 3.12 and assertions enabled. The finite toy domains below
check indexing conventions. The full-size production certificate remains
checks/indexed/indexed.py.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from fractions import Fraction as F


def C(n, i):
    return comb(n, i) if 0 <= i <= n else 0


def H(m, u, c, z):
    return F(sum(C(z, j)*C(m-z, u-j) for j in range(c+1)), C(m, u))


def runs(m):
    # 0 denotes inactive zero, 1 active zero, 2 nonzero.
    counts = Counter()
    for pattern in product(range(3), repeat=m):
        if not any(pattern[i-1:i+1] == (2, 0) for i in range(1, m)):
            counts[pattern.count(0), pattern.count(1)] += 1
    for x in range(m+1):
        for b in range(m-x+1):
            assert counts[x,b] == C(m-x,b)*C(x+b,b)


def spacings(m):
    for u in range(m+1):
        # Enumerate all nonadjacent subsets excluding active input 0.
        for c in range(u//2+1):
            patterns = [J for J in combinations(range(1, u), c)
                        if all(a+1<b for a,b in zip(J, J[1:]))]
            assert len(patterns)==C(u-c,c)
            tail = [H(m,u,c,z)*C(m,u) for z in range(m+1)]
            for J in patterns:
                histogram = Counter()
                for pos in combinations(range(1,m+1),u):
                    stops = pos[1:]+(m+1,)
                    wt = sum(b-a for i,(a,b) in enumerate(zip(pos,stops))
                             if i not in J)
                    histogram[m-wt] += 1
                residual = C(m,u)
                for z in range(m+1):
                    assert residual == tail[z]
                    residual -= histogram[z]
                assert residual == 0


def clipping(m):
    # Check all possible cutoffs and clipped slopes at toy lengths.
    # For E=e-g, H(z)*2^min(E,w*z,w*B) must not exceed the
    # envelope at z_* for the worst upper bound H(z).
    w=5
    assert 2**w>m
    for ell in range(m+1):
        for D in range(m//2+1):
            h=[H(m,ell,D,z) for z in range(m+1)]
            for z in range(m+1):
                if D<min(ell,z) and z<=m-ell+D and (z-D+1)*(ell-D+1)>=D*(m-z-ell+D):
                    assert h[z] <= F((D+1)*C(z,D)*C(m-z,ell-D), C(m,ell))
                if z<min(m,m-ell+D):
                    assert h[z+1] <= h[z] <= m*h[z+1]
            for E in range(-1,w*(m+1)+1):
                for B in range(m+1):
                    z0=min(m-ell+D,B,max(0,E//w))
                    bound=h[z0]*F(2)**min(E,w*B)
                    assert all(h[z]*F(2)**min(E,w*z,w*B)<=bound for z in range(m+1))


def fixed():
    m=4096
    n=262144
    T=99514
    assert 37702*n<T*T<37785*n
    assert n*(T-37702)//(T*T-n*37702)==823
    main=2*m*6-1+2*m-1+sum(length-4*(length//k) for length,k in
                              [(32768,4096),(16384,512),(8192,64)])
    words=main+(n-m)+36*32768+30*16384+26*8192
    blocks=1+(8*main+167)//168+(n-m)//21+3*32768+2*16384+2*8192
    assert (main,words,blocks)==(114014,2256222,165175)
    assert C(words+23,24)<2**(768-240)
    S=blocks+23
    K=2**128
    C0=2**256
    den=1-F(K+S-1,2**1600)
    a=F(K+1,2*C0)/den
    extra=F(2*S+S*(S+1),2*C0)/den
    assert K*a<F(1,2)+F(1,2**92) and K*extra<F(1,2**93)
    pset=F(1,2**168)+F(1,2**147)+F(24,2**160)
    assert K*pset<F('0.000001913')
    beta=F('0.375000001')
    assert (K*(pset+F(1,2**240)+extra)+max(F('0.874'),beta+F('3e-14')+K*a))<F('0.875002')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for m in range(1,10):
        runs(m)
        spacings(m)
        clipping(m)
    fixed()
    print('PASS Appendix G. Small pattern, spacing and clipping counts at m=1..9. Full-length arithmetic checks.')

