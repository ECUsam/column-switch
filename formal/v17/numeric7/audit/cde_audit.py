"""Independent finite checks for Appendices C--E. Python 3.12, no dependencies.

All tests use integers or fractions. The concentration arguments and the
underlying algebraic lemmas still require their mathematical proofs.
"""
from fractions import Fraction as F
from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable Python assertions")

GOLD = 2**64 - 2**32 + 1
PACK = (2013265921**2, 2130706433**2)


def gold_prefixes():
    # The seven elementary events in C.2. Compute the projective counts
    # without the scripts' moment helper. P_h = q^(32-h-4)*(33^h*q^4/32^h+1024*5^h).
    q = GOLD
    def count(h):
        return F(q)**(28-h) * (q**4*F(33, 32)**h + 1024*5**h)
    zero = comb(256, 36) * count(36) / (q-1)
    proper = sum(comb(5, j)*comb(256, 2**j+4)*j**(2**j+4)
                 for j in range(1, 5)) * F(1, q**4*(q-1))
    rank = F(comb(256, 2), q**5)
    for t in range(3, 26):
        rank += comb(256, t)*(
            F((q-1)**(t-1), q**32)
            + F(20**t, (q-1)*q**t)
            + F(30*5**t, (q-1)*q**14))
    lost = F(20**3, q**6)*sum(comb(256, 3)*comb(253, h-3) for h in range(28,34))
    a = 2**60
    moment = (1+F(2*a, q)+F(20*a*a, q*q))**256
    mass = q**64+sum(comb(5,j)*q**(2**j+2**(6-j))*a**(2*(2**j+3)) for j in range(1,5))
    pair = moment*mass/((q-1)*a**72)
    ray = F(q+1, q-1)*sum(
        comb(256, 72-h)*comb(72-h, h)*count(h)*F(2,q)**(72-2*h)
        for h in range(36))
    slope = q*comb(256, 5)*F(2,q)**5
    assert max(zero,proper,rank,lost,pair,ray,slope)<F(1, 2**147)
    assert 99514**2-262144*37785 == -2074844
    print("C.2--C.3: all seven elementary charges and the pairwise slack verified.")


def tails():
    # k, n, degree, upper rho, z, 1000 t, Z1, (b2,Z2,J'). No z for beta=0.
    gold = [(4096,32768,36,186152,242,203,4470,None),
            (512,16384,30,47856,29,72,581,(15,545,1318)),
            (64,8192,26,12255,5,12,78,(38,71,278))]
    packed = [(4096,32768,38,189008,242,203,4486,None),
              (512,16384,30,48636,29,72,585,(15,546,1331)),
              (64,8192,26,12470,0,0,79,None)]
    def union(N, a, E, u, q):
        assert E<u*a and a<=N
        assert comb(N,a) << (a+160) < q**(u*a-E)
    for q, rows in [(GOLD,gold),*( (x,packed) for x in PACK )]:
        for k,n,d,rho,z,j,Z,plane in rows:
            union(n,Z,k,1,q)
            if plane:
                b2,Z2,J1 = plane
                union(n,Z2,2*k,2,q)
                N = n*b2*(b2-1)//2
                assert N == n*comb(b2,2)
                union(N,J1,2*(k+b2-1),1,q)
            if not z:continue
            t = F(j,1000)
            r = F(rho,10**6)
            J = n//z+1
            # For h=z*(ell-1), (n/h) * binom(ell,2)=n*ell/(2z).
            for ell in range(2,J+1):
                h = z*(ell-1)
                assert h<=n and 2*z*comb(ell,2)==h*ell
            estimate = (F(68*n*J,50*z)*(r+(1-r)*t)**d)**z / t**k
            assert estimate < F(1,2**165),(q,k)
    for Z,T,L in [(32767,92714,2530),(36929,98424,2455)]:
        gap = T*T-262144*Z
        assert (L-1)*gap<=262144*(T-Z)<L*gap
    print("C.5--C.6, D: projection counts, exact edge and direction bounds and both RS-head list thresholds verified.")


def tensor():
    # mM choose u is updated by a factorial ratio. No tilt argument is needed.
    # b, k, n, Z, D (0 means Swift), T
    rows=[(8,16384,65536,19456,0,35714),(8,2048,32768,2432,0,8932),
          (8,256,8192,304,0,1580),(16,16384,65536,18432,39936,32318),
          (16,2048,32768,2432,5120,7800),(16,256,8192,304,640,1362)]
    L=2530
    f=lambda v:v*(v-1)*(3*L-4-v)
    for v in range(L+1):
        assert f(v)==6*(comb(v,2)*(L-v)+2*comb(v,3))
        if v>=2:assert f(v)-2*f(v-1)+f(v-2)==6*(L-v)
    count=0
    for b,k,n,Z,D,T in rows:
        r=k//b
        m=n//r
        if D:
            h=(n-Z)//(T-Z)
            x,w=divmod(T*L,n)
            assert (n-w)*f(x)+w*f(x+1)>L*(L-1)*(D*(L-2)+(3*Z-D)*max(0,h-2))
        else:
            assert L*(T*T-n*Z)>n*(T-Z) and (b-1)*r<=Z
        for d,tau in ((1,Z),(2,D)):
            if not tau:continue
            H=d*r
            c=1
            prev=0
            for M in range(1,H+1):
                u=((tau+1)*M+H-1)//H
                den=prod(range(prev+1,u+1))*prod(range(m*(M-1)-prev+1,m*M-u+1))
                c, rem=divmod(c*prod(range(m*(M-1)+1,m*M+1)),den)
                assert not rem
                prev=u
                if M in (1,H//2,H):assert c==comb(m*M,u)
                if M<d or (not D and M==1):continue
                assert b*M<u<=m*M
                orders=1 if d==M==1 else r
                lhs=2**165*H*(1 if D else 2)*orders*comb(H,M)*c
                # q+1 < 2^62 and q-1 > 2^61 for both fields. If this
                # coarser power-of-two test is inconclusive, use exact integers.
                if lhs.bit_length()+(62*M+2*u if d==2 else 0) > 61*(u-b*M+1):
                    for q in PACK:
                        assert lhs*((q+1)**M*3**u if d==2 else 1)<(q-1)*q**(u-b*M)
                count+=1
    assert all(2**61<q-1 and q+1<2**62 for q in PACK)
    print("E: verified both fields for",count,"support sizes, all list inequalities and all 2531 hit multiplicities.")


if __name__=="__main__":
    gold_prefixes()
    tails()
    tensor()
