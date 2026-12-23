"""Punctured RAA with systematic Taylor parity. x denotes n-u. See the setup lemma in the appendix."""
from array import array
from math import isqrt
import sys

if not __debug__:
    raise RuntimeError("Run without -O; proof checks use assertions.")
BASE = 1<<14
K = BASE
S = 1024
LOG_QMIN = 30*S + 925
assert 2013265920**S >= 1 << LOG_QMIN  # min(p-1) over both primes
def log_factorials(n):
    """f[i] <= S*log2(i!) < f[i]+4 using 97 leading bits.

    Every step loses at most a 1/(1+2^-96) factor from truncation.
    The final lookup retains 11 leading bits; each power is exact.
    1 + S*log2(1+1/1024) + S*n*log2(1+2^-96) < 4 for n<=2^22.
    """
    assert n <= 1 << 22
    f = array('q', [0])
    e, m = 0, 1 << 96
    look = [(i**S).bit_length()-1-10*S for i in range(1024,2048)]
    for i in range(1,n+1):
        m *= i
        shift = m.bit_length()-97
        m >>= shift
        e += shift
        f.append(e*S + look[(m >> 86)-1024])
    return f


def certify(R, d, Z, f, pad=0, base=1<<14):
    global K
    K=base+pad
    n = R*K
    assert d==1 and pad in [2,3] and base==16384
    assert 2 <= R <= 8 and 1 <= d and 1 <= Z < n and n*d < len(f)
    def choose(m,r):
        assert 0 <= r <= m
        return f[m]-f[r]-f[m-r]
    def hi(m,r):
        return choose(m,r)+4
    def lo(m,r):
        return choose(m,r)-8
    def maxbin(m,a,b):
        return hi(m,max(a,min(b,m//2)))

    # A contribution <= 2^-210 for each type is covered in advance.
    # Expensive singletons add their own rounded charge in these units.
    charge = K*(n+1)**2*(n//2+1)
    stack = [(1+pad,K,0,n,0,n,0,n//2)]
    boxes = 0
    while stack:
        boxes += 1
        t,T,x,X,b,B,c,D = stack.pop()
        # Range endpoints are inclusive. D is the upper bound on c.

        # x=n-u. For d=1 every occupied position is active.
        # No two consecutive active resets. u>=Rt-b and x>=b.
        X=min(X,n-(R*t+1)//2,n-R*t+B,n-2*c)
        B=min(B,X,R*T//2)
        D=min(D,(n-x)//2)
        T=min(T,(n-x+B)//R)
        x=max(x,b,Z-D)
        b=max(b,R*t-n+x)
        c=max(c,Z-X)
        if x>X or b>B or c>D or t>T or R*t-B>n-x or 2*b>R*T or 2*c>n-x:continue
        ell,h=n-X,n-x
        if ell-D>n-Z:continue
        # A=R*t active; P(u|reset pattern) = bin(u-1,A-b-1)*bin(x,b)/bin(n,A).
        A=maxbin(K,t,T)+maxbin(R*T-b,b,B)+maxbin(h-1,max(0,R*t-B-1),R*T-b-1)+maxbin(X,b,B)
        A-=min(lo(n,R*t),lo(n,R*T))
        A+=maxbin(h-c,c,D)+min(0,(T-b-c-1-pad)*LOG_QMIN)
        # H_Z(u,c) <= H_Z(ell,D). If its PMF increases up to D,
        # use (D+1) times the last mass, else use the bound one.
        if D < min(Z,ell) and (Z-D+1)*(ell-D+1) >= D*(n-Z-ell+D):
            A += min(0,hi(Z,D)+hi(n-Z,ell-D)-lo(n,ell)+(D+1).bit_length()*S)
        if A <= -210*S:
            continue
        if x==X and b==B and c==D and t==T:
            assert A <= -145*S, ("unresolved type",t,x,b,c,A)
            charge += 1 << (210-((-A)//S))
            assert charge <= 1 << 65, ("unresolved profile",R,d,Z,t,x,b,c,A/1024,boxes)
            continue
        left = [t,T,x,X,b,B,c,D]
        width = [(T-t)*R,X-x,B-b,D-c]
        j = 2*width.index(max(width))
        mid = (left[j]+left[j+1])//2
        right = left.copy()
        right[j] = mid+1
        left[j+1] = mid
        stack.extend((right,left))

    assert charge <= 1 << 65
    prior = 210-(charge-1).bit_length()
    return prior,boxes,charge
