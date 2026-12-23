"""Exact arithmetic audit for the two measured P1 profiles. Run without -O."""
from fractions import Fraction as F
from math import comb, isqrt, prod, log2
from functools import lru_cache
if not __debug__: raise RuntimeError('need assertions')
K=2**128
B=2013265921
k=16384
# hash gates: the oracle returns a ticket AND samples. Local cap < 0.49/K.
budget=F(49,100*K)
def tower(p,nr,cubic,g):
    assert all(p%j!=0 for j in range(2,isqrt(p)+1))
    assert pow(nr,(p-1)//2,p)==p-1
    def mul(x,y):
        a,b=x;c,d=y
        return ((a*c+nr*b*d)%p,(a*d+b*c)%p)
    e=(p*p-1)//3
    assert e*3==p*p-1
    a=(1,0);x=cubic
    while e:
        if e&1:a=mul(a,x)
        x=mul(x,x);e>>=1
    assert a!=(1,0)
    assert (p-1)%32768==0 and pow(g,(p-1)//2,p)==p-1
tower(B,11,(2,0),31)
tower(2130706433,3,(1,1),3)
# A non-power-of-two tree is padded to the next power of two. Include padding
# hashes in the proof, no free omission. Full multiproof bounds also cover it.
def auth(n,s,w):
    assert s<=n
    h=(n-1).bit_length()
    return s*w+32*(1+sum(min(1<<i,s) for i in range(h))-s)
def draw(n,T,g,extra=0):
    # Uniform distinct positions via partial Fisher-Yates. Preserve draw order.
    x=F(1);s=0
    while (x+extra)/2**g >= budget:
        x*=F(T-1-s,n-s);s+=1
    assert x==F(comb(T-1,s),comb(n,s))
    assert (x+extra)/2**g<budget
    return s,x
def bits(x):
    return round(-log2(float(x)),3)
def prime_head(n,z,T,L,p):
    q=p**6
    tau=1-F(n-T,p)
    assert tau>0
    A=L/tau; J=int(A); M=2**40
    anc=F(comb(J,2)*20,q)
    pre=A*p/q+A*p*p/(q*M)
    post=(2+2*A*p+M+3*J)/q
    assert max(anc,pre,post)<F(1,2**140)
    return [bits(x) for x in (anc,pre,post)]
def head(R,d,z,g=11,lim=512):
    n=R*k
    T=isqrt(n*z)+1
    while n*(T-z)//(T*T-n*z)>lim:T+=1
    L=n*(T-z)//(T*T-n*z)
    assert n>=T>z and 0<L<=lim
    local=[prime_head(n,z,T,L,p) for p in [B,2130706433]]
    s,x=draw(n,T,g,F(1,B**6))
    return (R,d,z,T,L,s,auth(n,s,248),bits(x),min(min(a) for a in local))
def pack(n):return (31*n+7)//8
@lru_cache(None)
def tail(n,m,mu,g=12,mode='uniform'):
    w=6*(k//m); H=m//mu; p=B
    assert m*H*mu==m*m and k%m==0 and w%2==0
    # For the target query count find smallest feasible r via a full search.
    def feasible(r,A):
        a=m+r;b=a+r+1
        if A<b or A<=r+m+5*mu-1 or mode=='power' and A<m+3*r:return False
        return comb(n,b)*(w if mode=='power' else 1)**(r+1)*2**145 < p**(r+1)*comb(A-r-1,a)
    def lim(s):
        l,h=m,n
        while h-l>1:
            mid=(l+h)//2
            if comb(mid-1,s)*100*K < 49*2**g*comb(n,s):l=mid
            else:h=mid
        return l
    best=10**9
    for s in range(1,200):
        A=lim(s)
        if A<=m+5*mu:continue
        by=auth(n,s,pack(w))+pack(2*m+5*mu)+pack(H*6)
        if by>=best:break
        for r in range(1,min(m,(A-m-1)//2+1)):
            if feasible(r,A):
                best=by-pack(2*m+5*mu)+pack(m+r)+pack(m+5*mu)
                ans=(n,m,mu,w,H,r,A,s,best)
                break
        if best<10**9: break
    n,m,mu,w,H,r,A,s,total=ans
    a=m+r;rho=r+1
    e=F(comb(n,a+rho)*(w if mode=='power' else 1)**rho,p**rho*comb(A-rho,a))
    assert e<F(1,2**145)
    assert A>=a+rho and A>max(a-1+5*mu,m+5*mu-1+r) and (mode!='power' or A>=m+3*r)
    assert F(H+r-1,p**6-p**3-p**2+p)<F(1,2**160)
    assert draw(n,A,g)[0]==s
    return ans+(bits(e),)
def fixed(g0,g1):
    return 32+pack(6)+pack(12)+32+8*((g0>0)+(g1>0))+14*pack(12)
