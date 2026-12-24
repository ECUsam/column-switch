"""Rational Switch Rev5. Standalone check of the *numerical* premises.

No imports from the implementation or earlier certificates. Requires Python 3.11+.
DKT means Dao, Kominers and Thaler, ePrint 2026/2056, 2 Nov 2026,
Theorem 5.1 and equations (22)-(28), (40). This uses that theorem as an input.
All decisions use integers or fractions. Output charge decimals round upwards.
"""
from fractions import Fraction as R
from math import comb, ceil, floor, isqrt
import csv
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
K=1<<128
C=K*K
H=1<<64
k=1<<14
m=1<<10
mu=32
cut=1<<40
heads={131072:(42200,72,4462,2465,11494,570102,8248225287196),
       98304:(37100,84,4756,2437,10771,547570,6802001278786)}
tails={16384:(271,1837,37),32768:(359,2101,30)}
specs=[("Standard",131072,16384,80901),("Lite",98304,16384,86309),
       ("Compact",131072,32768,77966),("Combined",98304,32768,83374)]
fields=[("BabyBear",2013265921,11,(2,0),31),("KoalaBear",2130706433,3,(1,1),3)]

def tower(p,d,xi,g):
    assert p>3 and not any(p%i==0 for i in range(2,isqrt(p)+1))
    assert pow(d,(p-1)//2,p)==p-1
    def mul(a,b):
        return ((a[0]*b[0]+d*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
    e=(p*p-1)//3
    a=(1,0)
    while e:
        if e&1:a=mul(a,xi)
        xi=mul(xi,xi)
        e//=2
    assert a!=(1,0) and mul(mul(a,a),a)==(1,0)
    for N in (131072,16384,32768):
        assert (p-1)%N==0
        w=pow(g,(p-1)//N,p)
        assert pow(w,N//2,p)==p-1
    assert len({(j%32768)*4+j//32768 for j in range(98304)})==98304

def list_parameters(n):
    T,_,mult,bd,jet,bz,L=heads[n]
    D=k-1
    rho,a,r=R(k,n),R(T,n),R(D,n)
    assert 2<=k<T<n and rho<a and n>=2/rho and (11-rho)**2>117
    # Isolate the positive root of 2u^4(u+3)^2=rho directly. Then
    # a1=(u+1)u^2(u+3), lambda=1/(2u(u+3)). No floating point roots.
    scale=10**45
    lo,hi=0,scale
    while lo+1<hi:
        mid=(lo+hi)//2
        if 2*n*mid**4*(mid+3*scale)**2 < k*scale**6:lo=mid
        else:hi=mid
    x,y=R(lo,scale),R(hi,scale)
    assert 2*x**4*(x+3)**2<rho<=2*y**4*(y+3)**2
    assert rho<x*x*(x+3)*(1+x)<y*y*(y+3)*(1+y)<a<=(1+rho)/2
    l,h=1/(2*y*(y+3)),1/(2*x*(x+3))
    assert R(1,2)<l<h<1
    def margin(lam_pos,lam_neg):
        return (lam_pos*a*a/(2*r)+r*lam_pos**3/6
                -a*lam_neg**2/2-lam_neg/4-R(1,24))
    low,high=margin(l,h),margin(h,l)
    assert 0<low<=high
    assert ceil((8*l+12)/high)==mult==ceil((8*h+12)/low)
    assert floor(l*mult)==bd==floor(h*mult)
    assert ceil(mult*a/r)==jet
    # Local rectangle dimensions minus the nonzero kernel starting at offset b.
    b=max((mult+1)//2,mult-bd)
    rect=(bd+1)*mult*(mult+1)//2
    local=rect-sum((2*i-mult+1)*(i+bd-mult+1) for i in range(b,mult))
    # Reverse the order of the jet sum. Count the triangular columns by derivative.
    dim=sum((jet-j)*(2*mult*T-D*(jet-1+j))//2 for j in range(bd+1))
    assert dim>local*n and max(1,(n*local*jet)//(dim-local*n))==bz
    bound=R(4*D*(n-D)*jet*bd,T-D)+(2*bd+1)*jet
    assert ceil(bound)+1==L

def upper(x,digits=12):
    i=ceil(x*10**digits)
    return f"{i//10**digits}.{i%10**digits:0{digits}d}"

def path(n,draws,width):
    # Work up the actual tree. At an odd level the final node has no sibling.
    branches=0
    while n>1:
        branches+=min(n//2,draws)
        n=(n+1)//2
    return 32*(1+branches-draws)+width*draws

def row(field,p,n,N,name,cap):
    T,s,mt,bd,jet,bz,L=heads[n]
    ell,A,u=tails[N]
    q,Q=p**2,p**6
    assert p>max(k-1,bd,jet,bz,mt) and Q==q**3 and cut>n
    sigma=1-R(n-T,q)
    J=floor(L/sigma)
    assert J==L<q
    lines=q*L/sigma
    anchor=R(361*comb(J,2),Q*Q)+196*lines**3/(Q**2*cut*(cut-1)*(cut-n))
    lift=R(2*J+cut,Q)+L*(R(q,Q)**2)/sigma+2*lines/Q**2
    assert K*(anchor+lift)<R(1,10000)
    b,r=m+ell,ell+1
    assert A==m+3*ell and b+r<=A and m+ell+5*mu<=A
    # Compute the binomial quotient without factorials or huge decimal logs.
    # C(N,b+r)/C(A-r,b) = C(N,r)/C(b+r,r) * C(N-r,b)/C(A-r,b).
    z=R(comb(N,r)*comb(N-r,b),comb(b+r,r)*comb(A-r,b))*R(96,p)**r
    zbits=z.denominator.bit_length()-z.numerator.bit_length()
    if (1<<zbits)*z>=1:zbits-=1
    assert zbits>=200 and 2**zbits*z<1<=2**(zbits+1)*z
    zeta=R(ell+31,Q-p**2-p**3+p)
    beta=max(anchor,lift,z,zeta,R(2,Q))
    eta0=R(T-1,n)**s+R(1,Q)
    eta1=R(A-1,N)**u
    alpha=max(8083118338527113*eta0,4047105660233115*eta1)/H
    B=2*((1<<(n-1).bit_length())+N)-1
    V=2**1344
    a=R((K+1)*V,2*(V*C-K+1))+R(B,C)
    bb=max(eta0,eta1)*R(1+H*K,C)
    left=K*(beta+bb+a)
    right=K*(alpha+a)/2
    assert K*beta<R(1,10000) and K*alpha<R(54268,100000)
    assert K*bb<R(1,10**14) and K*a<R(1,2)+R(1,1<<92)
    assert max(left,right)<R(522,1000)
    pack=lambda n:(31*n+7)//8
    size=80+32+2*8+sum(map(pack,[768,b,192,1184]+[12]*14))
    size+=path(n,s,pack(64))+path(N,u,pack(96))
    assert size==cap
    return [name,field,T,L,A,m+ell+5*mu,ell+31,zbits,
            upper(K*(anchor+lift),14),upper(K*alpha),upper(left),upper(right),
            upper(max(left,right)),cap]

def main():
    for n in heads:list_parameters(n)
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow("profile field T0 L A joint_min roots z_bits K_head K_alpha K_endpoint_0 K_endpoint_half K_max byte_cap".split())
    for name,p,d,xi,g in fields:
        tower(p,d,xi,g)
        for profile,n,N,cap in specs:
            out.writerow(row(name,p,n,N,profile,cap))

if __name__=="__main__":main()
