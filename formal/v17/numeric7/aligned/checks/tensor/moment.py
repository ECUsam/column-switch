"""Finite, conservative proof checks for the Cauchy + paired + sparse heads.
Uses only integer and rational comparisons in certification. Float calculations
merely choose a trial tilt. If the trial fails, the interval is subdivided.
Run from this directory using Python 3.10+ without -O. See the code appendices.
"""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
import candidate31 as c

K = 32768
N = 4*K
L = 2530
P = (2013265921, 2130706433)
GATES = c.PROFILES["fast"][1]
# b, f, slope field degree, weight mantissa, zero cap, agreement threshold, draws
PLAIN = (
    (4, 4, 1, 85, 67900, 94346, 247),
    (4, 4, 2, 105, 48865, 80041, 165),
    (4, 8, 1, 43, 70653, 136118, 124),
    (4, 8, 2, 53, 49759, 114240, 98),
    (8, 4, 1, 73, 54759, 84729, 186),
    (8, 4, 2, 99, 42811, 74920, 145),
    (8, 8, 1, 37, 56994, 122260, 107),
    (8, 8, 2, 50, 43593, 106931, 91),
    (16, 4, 2, 102, 39735, 72180, 136),
    (16, 8, 2, 51, 40468, 103029, 87),
    (16, 4, 1, 66, 48033, 79357, 162),
    (16, 8, 1, 34, 49996, 114512, 98),
)
# d -> Z, T, draws, allowed independent triple score
MIXED = {
    8: (47300, 78800, 160, None),
    10: (38000, 70600, 132, None),
    12: (36700, 69400, 128, None),
    16: (36700, 68500, 125, 88600),
    18: (36700, 63950, 113, 78330),
}
GRID = 4096
BINS = 4096
RISK = 192

def log_up(x,grid=GRID):
    # Positive rational x <= u*2^shift. 2^bit_length(u^grid) > u^grid.
    x = F(x)
    a,b = x.numerator,x.denominator
    assert a>0
    shift = a.bit_length()-b.bit_length()-40
    if shift>=0: b <<= shift
    else: a <<= -shift
    u = (a+b-1)//b
    return shift + F((u**grid).bit_length(),grid)

@lru_cache(None)
def moment(b,f,q,w):
    m=b*f
    r=K//b
    ell=r.bit_length()-1
    assert r*b==K and r==1<<ell and ell>=1
    assert (m+b)<q and w>1
    B=log_up(F(q+1,q-1))+2*b*log_up(q)
    B+=m*ell*log_up(1+F(2*(w-1),q))+m*log_up(1+F(w*w-1,q*q))
    return F(r,2)*(B+165)

def johnson(n,z,t):
    assert t*t>n*z and L*(t*t-n*z)>n*(t-z)

def check_plain(p,b,f,a,h,z,t):
    w=h<<(20 if a==1 else 50)
    q=p**a
    assert p>f*b+b
    assert moment(b,f,q,w)+log_up(F(1,q-1))+(z+1)*log_up(F(1,w))<0
    johnson(K*f,z,t)

def check_mixed(p,d):
    z,t,draws,D=MIXED[d]
    w=28215802
    lp=log_up(p)
    logM=moment(8,4,p,w)
    lw=-log_up(F(1,w))
    # On the good mother event, count nonzero vectors with zero fraction >= j/BINS.
    def count(j):
        return min(K*lp,logM-F(N*j,BINS)*lw)
    def term(j):
        return F(j,BINS)**d
    def tilt_loss(x,y=0):
        # The objective at a single positive integer W bounds the
        # probability without any optimization assumption.
        f1=F(1,p)+term(x)
        if not y:
            W=max(2,int(0.39/float(f1)))
            M=1+(W-1)*f1
            threshold=z+1
        else:
            f2=F(1,p*p)+term(x)/p+term(y)
            # Approximate minimizer for M(W) = 1+3*u*W+v*W^2.
            a,b=3*float(f1),float(f2)
            lam=(D+1)/N
            W=max(2,int(2*lam/((1-lam)*a+((1-lam)**2*a*a+4*(2-lam)*lam*b)**0.5)))
            M=1+3*(W-1)*f1+(W-1)*(W-2)*f2
            threshold=D+1
        return N*log_up(M,512)+threshold*log_up(F(1,W),512)
    visited=0
    @lru_cache(None)
    def loss(x,y):
        return tilt_loss(x,y)
    def bound(a,b,i=0,j=0):
        nonlocal visited
        # x1 in [a,b]/BINS, x2 in [i,j]/BINS, with x1>=x2.
        if i>b: return
        if j: a,j=max(a,i),min(b,j)
        c1=count(a)
        if c1<0:return
        exponent=c1
        if j:
            c2=count(i)
            if c2<0:return
            exponent+=c2+4*lp
        if exponent+loss(b,j)<-RISK:
            visited+=1
            return
        assert b-a>1 or j-i>1,(p,d,a,b,i,j,float(exponent+loss(b,j)))
        if b-a>=j-i:
            v=(a+b)//2
            bound(a,v,i,j)
            bound(v,b,i,j)
        else:
            v=(i+j)//2
            bound(a,b,i,v)
            bound(a,b,v,j)
    bound(0,BINS)
    zeros=visited
    if D is None:
        johnson(N,z,t)
    else:
        bound(0,BINS,0,BINS)
        line=(N-z)//(t-z)
        assert line>=2 and D<3*z
        a,r=divmod(L*t,N)
        def f(v):return v*(v-1)*(3*L-4-v)
        lower=F((N-r)*f(a)+r*f(a+1),L*(L-1)*(L-2))
        upper=D+F(line-2,L-2)*(3*z-D)
        assert lower>upper
    assert F(visited,2**RISK)<F(1,2**166)
    print("checked",p,d,zeros,visited-zeros,"boxes", flush=True)
    return visited

def wire(n,draws):
    s=(draws,58,30,21)
    lengths=(n,*c.LENGTHS[1:])
    return tuple(c.FIXED_BYTES+sum(func(*a) for a in zip(lengths,s,c.WIDTHS))
                 for func in (c.merkle_bytes,c.worst_tree_bytes))

def joint(p,n,z,t,draws,tail):
    q=p*p
    Q=q**3
    old=c.N
    try:
        c.N=n
        head=c.projection(q,Q,L,z,t,7*2**53)
    finally:
        c.N=old
    assert comb(L,2)<p
    rates=[F(a-1,m)**s+(F(28,Q)+c.DELTA[1] if i<3 else 0)
           for i,(m,a,s) in enumerate(zip((n,*c.LENGTHS[1:]),(t,*(r[4] for r in c.TAILS)),(draws,58,30,21)))]
    alpha=max(r*g/c.H for r,g in zip(rates,GATES))
    assert c.K*alpha<=F("0.874")
    setup=F(25,2**160)
    a=F(c.K+1,2*c.C)/(1-F(c.K-1,2**1600))
    b=max(rates)*F(1+c.H*c.K,c.C)
    scaled=c.K*(setup+max(alpha,max(head,tail,F(2,Q))+a+b))
    assert scaled<F("0.875020")
    return scaled

def verify():
    if not __debug__:raise SystemExit("Assertions required")
    c.check_tails()
    for p in P:
        tail=max(c.folds(row,p**6) for row in c.TAILS)
        for b,f,a,h,z,t,s in PLAIN:
            check_plain(p,b,f,a,h,z,t)
            joint(p,K*f,z,t,s,tail)
        for d,(z,t,s,D) in MIXED.items():
            check_mixed(p,d)
            joint(p,N,z,t,s,tail)
    for d,(z,t,s,D) in MIXED.items():
        mean,cap=wire(N,s)
        print("mixed",d,"Z",z,"T",t,"s",s,"mean KiB",float(mean/1024),"max B",cap)
    print("PASS both fields")
if __name__=="__main__":verify()
