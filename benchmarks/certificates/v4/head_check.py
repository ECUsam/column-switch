"""Two-anchor RS head certificates. Python >=3.11, no dependencies.

DKT uses Theorem 5.1, ePrint 2026/2056 (2 November 2026),
equations (22)-(28) and (40), following the project's dkt_head.py.
Only the numerical hypotheses, prescribed parameters and conversion of
(40) are checked here. The optional Johnson case uses only the
standard pairwise support-intersection argument.
"""
from fractions import Fraction as F
from math import comb, ceil, isqrt

K, U64, C = 2**128, 2**64, 2**256
G = 8_083_118_338_527_113
FIELDS = ((2013265921, 31), (2130706433, 3))
CASES = {
    # n, T, L, interpolation multiplicity, B_partial, B_jet,
    # local rank cap, global dimension, B_Z
    "old": (65536, 30920, 8999889007802, 6895, 3121, 13014,
            50769067986, 3375377454865654, 898795),
    "dkt5": (81920, 34200, 6299016735113, 5078, 2465, 10601,
             21362378901, 1783178267509080, 559258),
    "dkt6": (98304, 37100, 6802001278786, 4756, 2437, 10771,
             18277670645, 1832111499169598, 547570),
    "dkt8": (131072, 42200, 8248225287196, 4462, 2465, 11494,
             15983660388, 2137248466320942, 570102),
    "johnson8": (131072, 46400, 2682, None, None, None, None, None, None),
}
K_HEAD = 16384


def dkt(n, T):
    k, D = K_HEAD, K_HEAD-1
    rho, r, a = F(k, n), F(D, n), F(T, n)
    assert n >= 2/rho and 2 <= k < T < n
    if rho in (F(1, 8), F(1,6)):
        # With z=sqrt(rho/2) and u^2(u+3)=z, a1=z*(1+u),
        # lambda=(a1-z)/rho=u*z/rho.
        assert (11-rho)**2 > 9*13
        floor_z = isqrt((rho.numerator<<200)//(2*rho.denominator))
        z0,z1=F(floor_z,2**100),F(floor_z+1,2**100)
        assert z0*z0 <= rho/2 < z1*z1
        lower,upper=F(0),F(1)
        curve = lambda x: (x*x*(x+3))**2-rho/2
        for _ in range(90):
            mid=(lower+upper)/2
            if curve(mid)<0:
                lower=mid
            else:
                upper=mid
        assert curve(lower)<0<=curve(upper)
        assert rho < z0*(1+lower) <= z1*(1+upper) < a <= (1+rho)/2
        lo,hi = lower*z0/rho,upper*z1/rho
        assert F(1,2) < lo <= hi < 1
        rank_lo, rank_hi = lo/4+F(1,24), hi/4+F(1,24)
    else:
        assert rho in (F(1, 4),F(1, 5)) and (11-rho)**2 < 9*13
        curve = lambda x: (8-rho)*x*x-6*rho*x-rho*(5-4*rho)
        assert rho < a <= (1+rho)/2 and curve(rho) < 0 < curve(a)
        lo = hi = 3*(1-a)/(2*(2-rho))
        assert hi <= F(1,2)
        rank_lo = rank_hi = lo/2-lo**2/2+lo**3/3
    assert 0 < lo <= hi < a/rho
    ml = lo*a*a/(2*r)-a*hi**2/2+r*lo**3/6-rank_hi
    mh = hi*a*a/(2*r)-a*lo**2/2+r*hi**3/6-rank_lo
    assert 0 < ml <= mh
    m = ceil(4*(2*lo+3)/mh)
    assert m == ceil(4*(2*hi+3)/ml) and m*ml > 2*hi+3
    bd = int(lo*m)
    assert bd == int(hi*m)
    jet = ceil(m*a/r)
    assert 0 < bd <= jet and (jet-1)*D < m*T <= jet*D
    local = sum((i+1)*(bd+1) - max(2*i-m+1,0)*max(i+bd-m+1,0)
                for i in range(m))
    dim = sum((min(i,bd)+1)*max(m*T-D*i,0) for i in range(jet+1))
    assert dim > n*local
    Bz = max(1,n*local*jet//(dim-n*local))
    for p, _ in FIELDS:
        assert p > max(D, bd, Bz, m, jet)
    upper = 4*D*F(n-D,T-D)*jet*bd + 2*jet*bd + jet
    L = 1+ceil(upper)
    assert upper < L < 2**44
    return n, T, L, m, bd, jet, local, dim, Bz


def johnson(n,T):
    D = K_HEAD-1
    assert T*T > n*D
    upper = F(n*(n-D), T*T-n*D)
    L = 1+ceil(upper)
    assert upper < L
    return n, T, L, None, None, None, None, None, None


def head(p, generator, n, T, L):
    assert p > 2 and all(p % j for j in range(2,isqrt(p)+1))
    # The punctured cases do not require n dividing p-1. Select n
    # distinct positions of the enclosing two-power domain.
    length = 1 << (n-1).bit_length()
    assert length in (2**16,2**17) and (p-1)%length == 0
    root = pow(generator,(p-1)//length,p)
    assert pow(root,length,p) == 1 and pow(root,length//2,p) == p-1
    if n!=length:
        assert n in (5*K_HEAD,6*K_HEAD) and length==8*K_HEAD
        # Either omega^c (0<=c<6) or g^c times the subgroup of size k.
        for base in (root, generator):
            assert len({pow(base,c*K_HEAD,p) for c in range(n//K_HEAD)})==n//K_HEAD
    q, Q = p**2, p**6
    sigma, m = 1-F(n-T,q), 2**40
    assert 0 < sigma <= 1 and m > n
    J, A = L//sigma, L*q/sigma
    assert J == L
    anc = F(19**2*comb(J,2),Q**2)+14**2*A**3/(Q**2*m*(m-1)*(m-n))
    proj = F(2*J+m,Q)+L/(sigma*q**4)+2*A/Q**2
    assert K*anc < F("6e-13") and K*(anc+proj) < F("0.0000976")
    print('  p, omega, K*anchor, K*projection, K*sum',p,root,
          *(f'{float(K*x):.15g}' for x in (anc,proj,anc+proj)))
    return anc,proj


def gate(n,T,s,g,p):
    return K*F(g,U64)*(F(T-1,n)**s+F(1,p**6))


def wire(n,s,width=256):
    """Expected bytes and attained upper bound; public empty stubs cost zero."""
    assert width>=32 and 1<=s<=n
    h=(n-1).bit_length()
    def hit(length):
        return 1-F(n-length,n)**s
    # A hit parent contributes two child slots if it has both children.
    # The last unary parent at a level contributes only one. Subtracting
    # all non-root hits leaves 1 + the number of hit binary parents - leaves.
    mean,peak=32+(width-32)*n*hit(1),32+(width-32)*s
    for j in range(h):
        size=1<<(h-j)
        full,rem=divmod(n,size)
        two=full+int(rem>size//2)
        mean+=32*(full*hit(size)+(hit(rem) if rem>size//2 else 0))
        peak+=32*min(s,two)

    ids=[int(f"{v:0{h}b}"[::-1],2) for v in range(1<<h)]
    # Concrete indices reaching every counted maximum for these cases.
    active=set([v for v in ids if v<n][:s])
    count=n
    actual=s*width
    while count>1:
        actual+=32*sum((i^1)<count and (i^1) not in active for i in active)
        active={i//2 for i in active}
        count=(count+1)//2
    assert actual==peak
    return mean,peak

def audit():
    costs = {'old':(108,59392),'dkt5':(93,52736),'dkt6':(84,48768),
             'dkt8':(72,43264),'johnson8':(79,47072)}
    for label,want in CASES.items():
        n,T,L = want[:3]
        print(label, 'n T L', n,T,L)
        assert (johnson if label=='johnson8' else dkt)(n,T)==want
        for p,generator in FIELDS:
            head(p,generator,n,T,L)
        for bits in (0,2,3):
            g = G>>bits
            assert 2**44 <= g < U64
            cap = F(874,1000)
            s = next(i for i in range(1,129) if gate(n,T,i,g,FIELDS[0][0]) <= cap)
            for p,_ in FIELDS:
                assert gate(n,T,s,g,p) <= cap < gate(n,T,s-1,g,p)
            mean,peak = wire(n,s)
            print('  extra bits, g, s, K*alpha0, mean B, max B',
                  bits,g,s,f'{float(gate(n,T,s,g,FIELDS[0][0])):.14g}',f'{float(mean):.8f}',peak)
            if not bits:
                assert (s,peak)==costs[label]
                # Reference wire only, uses a 269-degree multiplier, 1184
                # coefficients in the second message and 37 tail queries.
                tailmean,tailpeak=wire(16384,37,384)
                fixed=80+3072+32+16+14*48+32*24+4*(1024+269+1184)
                assert fixed==14548 and tailpeak==24544
                for r in (269,271):
                    fixed_r=fixed+4*(r-269)
                    print('  reference r, mean KiB, max B',r,
                          float((fixed_r+mean+tailmean)/1024),fixed_r+peak+tailpeak)
                    if label=='dkt6':
                        assert fixed_r+peak+tailpeak==87860+4*(r-269) < 86*1024
        padded=1<<(n-1).bit_length()
        B=1+(2*padded-1)+(2*16384-1)
        assert K*F(B,C) < F(1,2**109)
        print('  if tail n=16384, levels and B*', padded.bit_length()+(16384).bit_length(), B)
    print('PASS two-anchor head and alternative profiles')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled')
    audit()

