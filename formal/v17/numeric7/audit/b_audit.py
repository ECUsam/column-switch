"""Independent rational accounting for Appendix B and the online variant of G.
Run Python 3.12 with assertions enabled. No oracle security is tested.
The inputs are the paper's finite code, list and exceptional-prefix bounds.
The per-profile scripts check those inputs separately.
"""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions.")
K,H,C,V = 2**128,2**64,2**256,2**1344
p0 = 2**64-2**32+1
primes = (2013265921,2130706433)
hg = (80854648116131,61912810871891,252768709128434,1142167875243927)
hp = (7611029118408539,3948581153541897,60930215699414710,42407328622253156)
d1,d2,d3,d4 = (F(11,32*K),F(16,K),F(9,32*K),F(9,32*K))
tails = F(24,2**160)
# n, k, thresholds, list caps, draws, setup bound, beta cap, total cap
n4,k4 = (262144,32768,16384,8192),(32768,4096,512,64)
n3,k3 = (65536,32768,8192),(16384,2048,256)
goldL = (220000,2426,36458,276944)
bearL = (2530,2426,36458,3754)
rows = {
 'p79':(n4,k4,(99514,8192,1024,128),goldL,(79,55,28,19),
        tails+F(10,2**147),'0.375000001','0.8750191'),
 'Indexed':(n4,k4,(99514,8192,1024,128),goldL,(79,55,28,19),
            tails+F(1,2**147)+F(1,2**168),'0.375000001','0.875002'),
 'Fast':(n4,k4,(92714,8192,1024,160),bearL,(78,58,30,21),
         tails,'0.345211','0.874001'),
 'Block':(n4,k4,(98424,8192,1024,160),(2455,*bearL[1:]),(83,58,30,21),
          tails+F(1,2**165),'0.345211','0.874001'),
 'Swift':(n3,k3,(35714,8932,1580),(2530,)*3,(134,62,51),
          F(3,2**165),'0.343751','0.843751'),
 'Dense16':(n3,k3,(32318,7800,1362),(2530,)*3,(115,57,47),
            F(3,2**164),'0.343751','0.843751'),
 'Pure':(n4,k4,(92714,11589,2894,720),bearL,(78,78,48,35),
         0,'0.375000001','0.875020'),
 'Parity':((524288,131072,32768,8192),k4,(131148,23190,4093,720),bearL,
           (59,47,40,35),0,'0.375000001','0.875020'),
 'Exact':((524288,131072,65536,32768),k4,(131148,23190,5788,1441),bearL,
          (59,47,35,27),0,'0.375000001','0.875020'),
}

def setup_g():
    # Appendix G. 23 additional blocks make 24 rejections necessary for overflow.
    A=114014+258048+36*32768+30*16384+26*8192
    S=1+(8*114014+167)//168+12288+3*32768+2*16384+2*8192+23
    assert A==2256222 and S==165198
    assert F(comb(A+23,24),2**768)<F(1,2**240)
    return S

def audit(name,p):
    n,k,T,L,s,pset,beta_cap,total_cap=rows[name]
    gold=p==p0
    q=p if gold else p*p
    Q=q**3
    assert len(n)==len(k)==len(T)==len(L)==len(s)
    assert all(k[i-1]==8*k[i] for i in range(1,len(k)))
    assert all(comb(x,2)<q for x in L)
    m=(q-1)//3 if gold else 7*2**53
    sigma=1-F(n[0]-T[0],q)
    J,A=L[0]//sigma,L[0]*q/sigma
    assert J==L[0] and m>n[0]
    anc=F(20*comb(J,2),Q)+15*A**3/(Q*m*(m-1)*(m-n[0]))
    proj=F(2*J+m,Q)+L[0]/(sigma*q**4)+2*A/Q**2
    gates=(hg if gold else hp)[:len(n)]
    fees=[anc,proj,F(1,Q),F(2,Q)]
    etas=[]
    for i,(ni,ki,Ti,Li,si) in enumerate(zip(n,k,T,L,s)):
        last=i==len(k)-1
        assert 0<Ti<ni and (last or si>=28)
        etas.append(F(Ti-1,ni)**si+(0 if last else F(28,Q)+d2))
        if i:
            factor=F(1) if gold else F(5,512) if ki==64 else F(1,128)
            fees += [
                F(comb(Li,2)*(8*ki+1),Q)+d1,
                (2**60*factor+2+4*Li)/Q+d3,
                (2**60*factor+2+2*Li)/Q+d4,
                (3*2**61*factor+2+2*Li)/Q,
            ]
    if gold:
        assert tuple(F("0.874")*H//(K*e) for e in etas)==gates
    alpha=max(e*h/H for e,h in zip(etas,gates))
    beta=max(fees)
    assert K*alpha<=F("0.874") and K*beta<F(beta_cap)
    S=setup_g() if name=='Indexed' else 0
    if S:pset+=F(1,2**240)
    def bound(lo,hi):
        # Upper bound on K times total failure divided by t for lo <= t <= hi.
        den=1-F(hi+S-1,V*C)
        a=F(hi+1,2*C)/den
        b=max(etas)*F(1+H*hi,C)
        correction=F(2*lo*S+S*(S+1),2*C*lo)/den
        return K*(F(pset,lo)+correction+max(alpha,beta+a+b))
    coarse=bound(1,K)
    two=max(bound(1,K//2),bound(K//2+1,K))
    assert coarse<F(total_cap) and two<F("0.875000001")
    if gold:
        assert F("0.875")<two
        assert K*pset<F("0.00001908")
        assert K*max(etas)*F(1+H*K,C)<F(3,10**14)
    print(name,p,*(f"{float(v):.13f}" for v in (K*anc,K*proj,K*alpha,K*beta,coarse,two)))

print("Profile p scaled_anchor scaled_projection scaled_alpha scaled_beta coarse split")
for name in rows:
    for p in ((p0,) if name in ('p79','Indexed') else primes):
        audit(name,p)
print("PASS 16 rows, exact rational composition bounds")
