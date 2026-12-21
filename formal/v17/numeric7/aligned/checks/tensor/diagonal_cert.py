"""Integer support certificate for G=[[1,1],[1,2]], not Walsh-Hadamard.
See the additive code appendix. No external packages. Run python -B diagonal_cert.py (without -O).
The returned draw counts check the work gates; compose with the projection
and fold charges in wide_cert.py for a chosen fixed protocol configuration.
"""
from fractions import Fraction as F
from math import comb, isqrt

PRIMES = (2013265921, 2130706433)
K = {65536: 16384, 32768: 2048, 16384: 256, 8192: 256}
STAGE = {65536: 0, 32768: 1, 16384: 2, 8192: 2}
GATES = (7611029118408539, 3948581153541897, 60930215699414710)
BASES = (4, 8, 16, 32)
L = 2530
# Z[(degree,n)] in order b=4,8,16,32.
Z = {
 (1,65536):(28672,23552,20992,19456),
 (1,32768):(3840,3200,2816,2624),
 (1,16384):(512,416,376,352),
 (1,8192):(480,400,360,340),
 (2,65536):(20480,19456,18432,17664),
 (2,32768):(2816,2432,2368,2304),
 (2,16384):(352,320,304,296),
 (2,8192):(352,304,296,292),
}

def up(x):
    """Rational strict upper bound on log2 of a positive rational."""
    x = F(x)
    assert x > 0
    a,b = x.numerator,x.denominator
    return F((a**256).bit_length()-(b**256).bit_length()+1,256)

def certify(q,k,n,b,z):
    r = k//b
    m = n//r
    assert k==r*b and n==r*m and r>1 and r&(r-1)==0
    assert 4<=b<m and m+b<PRIMES[0]
    assert (b-1)*r<=z<n//2 and comb(L,2)<q
    # (q/(q-1))^n <= 1/(1-n/q) < 2 by Bernoulli.
    assert 2*n<q
    # Support 1 is deterministic. For 2<=t<=64 the exact integer
    # binomial and ceiling tests charge less than 2^-165 / r each.
    for t in range(2,min(64,r)+1):
        u=((z+1)*t+r-1)//r
        assert b*t<u<=m*t
        assert 2**166*r*r*comb(r,t)*comb(m*t,u)<(q-1)**(u-b*t+1), (q,k,n,b,z,t)
    if r<=64:return
    # t>64. With h=(n-z-1)/(z+1) we have 1<h<q-1.
    # binom(mt,u) <= (1+1/h)^(mt)*h^u.  Use u >= (z+1)t/r
    # on (h/(q-1))^u. Also binom(r,t) <= (e*r/t)^t < (3*r/65)^t.
    h=F(n-z-1,z+1)
    assert 1<h<q-1
    cost=up(F(3*r,65))+m*up(1+1/h)+F(z+1,r)*up(h)+F(z+1-k,r)*up(F(1,q-1))
    assert cost<0 and 166+2*up(r)+up(F(1,q-1))+65*cost<0, (q,k,n,b,z,cost)

def check(p,n,b,degree=2):
    """Return (Z,T,L,draws) for one fixed table."""
    assert p in PRIMES and degree in (1,2)
    z=Z[degree,n][BASES.index(b)]
    certify(p**degree,K[n],n,b,z)
    T=isqrt(n*z)+1
    while L*(T*T-n*z)<=n*(T-z):
        T+=1
    assert z<T<n and L*(T*T-n*z)>n*(T-z)
    i=STAGE[n]
    extra=F(28,p**6)+F(32,2**129) if i<2 else 0
    for s in range(28,512):
        if (F(T-1,n)**s+extra)*2**64*GATES[i]<=F(874,1000):
            return z,T,L,s
    raise AssertionError("draw count")

if __name__=='__main__':
    if not __debug__:raise SystemExit("Enable assertions")
    for p in PRIMES:
        for degree in (1,2):
            for n in K:
                for b in BASES:
                    print(p,degree,n,b,*check(p,n,b,degree))
    print("PASS 64 single-table certificates")
