"""Proof by integer intervals for direct two-accumulator first-table codes.

Run via audit.py with Python >= 3.11. Z is the *first forbidden* zero count.

Message length k, expansion R, n=R*k. Shuffle R*d labelled copies per
input uniformly into n groups of d. Apply a weighted group sum, a prefix
sum, an independent uniform permutation, a coordinatewise rescaling and
another prefix sum. All weights and scalings are independent uniform
nonzero scalars. The setup consists of exactly these public choices.

Fix input support t, first inactive and active zero counts x and b, then
u=n-x-b nonzero values. The nonzero runs must end before a marked active
zero or at the end. There are at most binom(x+b,b) binom(n-x,b) first
patterns. All R*d*t labelled copies of the support have to avoid x
groups, a binom(d*(n-x),R*d*t) / binom(d*n,R*d*t) fraction.
Let c denote the number of second active zeros. The first active step
cannot vanish; consecutive active zeros are impossible. Thus at most
binom(u-c,c) patterns. The u ordered nonzero locations in the second
pass are a uniform subset. Their gaps, with the leading gap increased
by one, form a uniform positive composition of n+1 into u+1 parts.
The weight is the sum of u-c selected gaps for each fixed zero pattern,
so >= Z zeros has probability H_Z(u,c) = Pr[Hyp(n,Z,u) <= c].
Use H_Z(0,0)=1. Each specified active reset costs at most 1/(p-1)
after fixing permutations and the message. The existence charge is
min(1,(p-1)**(t-1-b-c)) by scaling the first nonzero input to one.

The script multiplies these bounds by binom(k,t), then sums over all
t,x,b,c. The proof union is per fixed profile, not simultaneous over
all profiles. A sampled seed expanded by a computational PRG is NOT the
product distribution used here. No estimate of run time is certified.
"""
from array import array
from math import isqrt
import sys

if not __debug__:
    raise RuntimeError("Run without -O; proof checks use assertions.")
K = 1 << 14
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


def certify(R, d, Z, f):
    n = R*K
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
    stack = [(1,K,0,n,0,n,0,n//2)]
    boxes = 0
    while stack:
        boxes += 1
        t,T,x,X,b,B,c,D = stack.pop()
        # Range endpoints are inclusive. D is the upper bound on c.
        X = min(X,n-R*t,n-b-2*c)
        B = min(B,n-x-2*c,R*d*T)
        D = min(D,(n-x-b)//2)
        T = min(T,(n-x)//R)
        if x>X or b>B or c>D or t>T or X+B+D < Z:
            continue
        ell, h = max(0,n-X-B,2*c), n-x-b
        if ell>h or ell-D > n-Z:
            continue
        # Avoidance probability is nonincreasing in x and t.
        A = maxbin(K,t,T)+maxbin(n-x,b,B)+maxbin(min(n,X+B),b,B)
        A += hi(d*(n-x),R*d*t)-lo(d*n,R*d*t)
        A += maxbin(h-c,c,D)+min(0,(T-b-c-1)*LOG_QMIN)
        # H_Z(u,c) <= H_Z(ell,D). If its PMF increases up to D,
        # use (D+1) times the last mass, else use the bound one.
        if D < min(Z,ell) and (Z-D+1)*(ell-D+1) >= D*(n-Z-ell+D):
            A += min(0,hi(Z,D)+hi(n-Z,ell-D)-lo(n,ell)+(D+1).bit_length()*S)
        if A <= -210*S:
            continue
        if x==X and b==B and c==D and t==T:
            assert A <= -145*S, ("unresolved type",t,x,b,c,A)
            charge += 1 << (210-((-A)//S))
            assert charge <= 1 << 65, ("unresolved profile",R,d,Z)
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
    return prior, boxes, charge
