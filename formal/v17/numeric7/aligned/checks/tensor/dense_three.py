"""Three-word certificate for INDEPENDENT UNIFORM dense seed matrices, zero included.
No scaled-Cauchy assumption. See the additive code appendix. Run python -B dense_three.py.
"""
from fractions import Fraction as F
from math import comb
from diagonal_cert import up, PRIMES, K, STAGE, GATES, BASES, L

# (Z,D) by (field degree,n) in ascending b = 4,8,16,32 order.
LIMIT = {
 (1,65536):((36864,73728),(26624,55296),(22528,46080),(20480,42496)),
 (1,32768):((5120,10240),(3584,7424),(3072,6272),(2752,5696)),
 (1,16384):((640,1280),(480,992),(416,832),(368,776)),
 (1,8192): ((640,1280),(480,960),(400,800),(360,744)),
 (2,65536):((24576,53248),(20480,43008),(18432,39936),(17920,37376)),
 (2,32768):((3072,6656),(2560,5632),(2432,5120),(2304,4864)),
 (2,16384):((384,832),(352,736),(320,656),(304,624)),
 (2,8192): ((384,832),(320,704),(304,640),(296,616)),
}

def bound(q,r,m,b,degree,threshold):
    # degree = dimension of ambient column symbol space, not field degree.
    h=degree*r
    mult=1 if degree==1 else 3
    lines=1 if degree==1 else q+1
    for M in range(degree,min(h,64)+1):
        u=((threshold+1)*M+h-1)//h
        orders=1 if degree==1 and M==1 else r
        assert b*M<u<=m*M
        cost=orders*comb(h,M)*lines**M*comb(m*M,u)*mult**u
        assert 2**165*h*cost < (q-1)*q**(u-b*M), (q,r,m,b,degree,M)
    if h<=64:return
    a=F(threshold+1,h)
    tilt=m/a-1
    assert 0<mult*tilt<q
    c=(up(F(3*h,65))+up(lines)+m*up(1+1/tilt)+
       a*up(mult*tilt)+(a-b)*up(F(1,q)))
    assert c<0 and 165+up(h*r)+up(F(1,q-1))+65*c<0, (q,r,m,b,degree,c)

def beats(n,Z,D,T):
    v,remainder=divmod(T*L,n)
    def f(i):return i*(i-1)*(3*L-4-i)
    low=F((n-remainder)*f(v)+remainder*f(v+1),L*(L-1)*(L-2))
    line=(n-Z)//(T-Z)
    return low>D+F(max(0,line-2),L-2)*(3*Z-D)

def check(p,n,b,degree=2):
    """Return Z,D,T,L,s. Combines two 2^-165 setup charges per table."""
    assert p in PRIMES and degree in (1,2)
    q=p**degree
    Z,D=LIMIT[degree,n][BASES.index(b)]
    r=K[n]//b
    m=n//r
    assert b*r==K[n] and r*m==n and r&(r-1)==0 and comb(L,2)<q
    assert 0<2*Z<=D<min(3*Z,2*n)
    bound(q,r,m,b,1,Z)
    bound(q,r,m,b,2,D)
    lo,hi=Z,n
    while hi-lo>1:
        mid=(lo+hi)//2
        if beats(n,Z,D,mid):hi=mid
        else:lo=mid
    T=hi
    assert Z<T<n and beats(n,Z,D,T)
    i=STAGE[n]
    extra=F(28,p**6)+F(32,2**129) if i<2 else 0
    for s in range(28,512):
        if (F(T-1,n)**s+extra)*2**64*GATES[i]<=F(874,1000):
            return Z,D,T,L,s
    raise AssertionError("draw count")

if __name__=='__main__':
    if not __debug__:raise SystemExit("Enable assertions")
    for p in PRIMES:
        for degree in (1,2):
            for n in K:
                for b in BASES:
                    print(p,degree,n,b,*check(p,n,b,degree))
    print("PASS 64 independent dense-seed certificates")
