"""v4 exact finite-parameter checks for the rational Column Switch.

Run python -B security.py [--six] [--large-tail] [--raw32] [--exact].
Run python -B security.py --all for all eight fixed profiles.
Python >=3.11; use the accompanying head_check.py. No third-party packages.
This is a parameter certificate conditional on DKT Theorem 5.1 and the
algebraic and shared ideal oracle proofs, not a concrete hash claim.
Integer and rational arithmetic throughout, floats for display only.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha3_256
from itertools import product
from math import ceil, comb, isqrt

from head_check import CASES, dkt, head as check_head, wire as head_wire


K, H, C, V = 2**128, 2**64, 2**256, 2**1344
GATES = (8083118338527113, 4047105660233115)
HEAD_K, TAIL_K, ROWS, MU, HEIGHT = 16384, 1024, 96, 32, 32
FIELDS = (('BabyBear', 2013265921, 11, (2,0), 31),
          ('KoalaBear', 2130706433, 3, (1,1), 3))
# Keys are (six, large_tail, raw32); values fixed, max, floor(E[bytes]*1e6).
WIRE = {
    (False, False, False): (14113, 80901, 78021150446),
    (True,  False, False): (14113, 86309, 83098276463),
    (False, False, True):  (14556, 82364, 79483507022),
    (True,  False, True):  (14556, 87868, 84656505404),
    (False, True,  False): (14454, 77966, 75246472792),
    (True,  True,  False): (14454, 83374, 80323598810),
    (False, True,  True):  (14908, 79356, 76636157558),
    (True,  True,  True):  (14908, 84860, 81809155941),
}


@dataclass(frozen=True)
class Profile:
    six: bool
    large: bool
    raw: bool

    @property
    def hc(self):
        return CASES['dkt6' if self.six else 'dkt8']

    @property
    def tc(self):
        # n, polynomial multiplier degree, acceptance threshold, draws
        return (32768,359,2101,30) if self.large else (16384,271,1837,37)

    @property
    def s0(self):
        return 84 if self.six else 72

    @property
    def bits(self):
        return 32 if self.raw else 31


@lru_cache(None)
def tower(p, nr, cubic, generator):
    assert p > 2 and all(p % j for j in range(2, isqrt(p)+1))
    assert pow(nr, (p-1)//2, p) == p-1 and (p*p-1) % 3 == 0

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c + nr*b*d) % p, (a*d + b*c) % p)

    y = (1, 0)
    for bit in bin((p*p-1)//3)[2:]:
        y = mul(y, y)
        if bit == "1":
            y = mul(y, cubic)
    assert y != (1, 0) and mul(mul(y, y), y) == (1, 0)
    for n in (131072, 16384, 32768):
        assert n & (n-1) == 0 and (p-1) % n == 0
        assert pow(pow(generator, (p-1)//n, p), n//2, p) == p-1


@lru_cache(None)
def head(p, generator, six):
    row = CASES['dkt6' if six else 'dkt8']
    n, T, L = row[:3]
    assert dkt(n,T)==row
    if six:
        # Three 32768-cosets within the order-131072 group.
        w = pow(generator, (p-1)//131072, p)
        assert len({pow(w,c*32768,p) for c in range(3)}) == 3
        exponents = {j//32768+4*(j%32768) for j in range(n)}
        assert len(exponents) == n and min(exponents) == 0 and max(exponents) < 131072
        # Draw a 17-bit index until below n. No biased reduction.
        assert F(n, 131072) == F(3,4)
    else:
        assert n == 131072
    return check_head(p,generator,n,T,L)


@lru_cache(None)
def tail(p, tc):
    n, r, A, s = tc
    k = TAIL_K
    assert HEAD_K == 16*k == 2**14 and k == MU*HEIGHT
    assert ROWS == 16*6 and 2**9*HEIGHT == HEAD_K
    rho, N, k2 = r+1, k+r, k+5*MU
    A0 = N+rho
    assert A0 <= A == k+3*r <= n and A-rho >= N and k2 == 1184
    # Uniqueness, linearity over the algebraic closure, second link.
    uniq, linear, link = N+r-1, N+2*r-1, max(r+k2-1,5*MU+N-1)
    assert uniq < A0 and linear < A and link < A
    assert all(N+(MU-1)*d <= MU*(HEIGHT+r) for d in range(r+1))
    for_const = (rho,N,A0,A-rho,uniq,linear,link,HEIGHT+r-1,2*rho,
                 ceil(F(2*rho*4,168)),s)
    if n == 16384:
        assert for_const == (272,1295,1567,1565,1565,1836,1454,302,544,13,37)
        target = (200,222)
    else:
        assert n == 32768
        assert for_const == (360,1383,1743,1741,1741,2100,1542,390,720,18,30)
        target = (209,238)
    assert 0 < F(2**31-p,2**31) < F(1,16)
    Q = p**6
    full = Q-p**3-p**2+p
    assert 0 < full < Q
    # Powers ensemble costs the factor ROWS**rho. The bound is uniform
    # in the response and includes the large-set counting denominator.
    z = F(comb(n,A0)*ROWS**rho, p**rho*comb(A-rho,N))
    zeta = F(HEIGHT+r-1,full)
    assert z < F(1,2**target[p==2130706433])
    assert zeta < F(HEIGHT+r-1,Q-p**3-p**2) and K*zeta < F('1e-14')
    return z,zeta


def gate_charges(p, cfg):
    n0, T, _ = cfg.hc[:3]
    n1, _, A, s1 = cfg.tc
    eta = (F(T-1,n0)**cfg.s0 + F(1,p**6), F(A-1,n1)**s1)
    assert 2**44 <= min(GATES) and max(GATES) < H
    fees = tuple(F(g,H)*e for g,e in zip(GATES,eta,strict=True))
    assert all(0 < e < 1 for e in eta)
    assert K*fees[0] < F("0.420673" if cfg.six else "0.542675")
    assert K*fees[1] < F("0.119164" if cfg.large else "0.504448")
    print('  K*gate costs', *(f'{float(K*x):.14g}' for x in fees))
    return max(fees),max(eta)


def compression_targets(cfg):
    TAIL_N=cfg.tc[0]
    # Use the containing tree as the index mask upper bound, including for 6x.
    specs = ((131072, 32*2*4), (TAIL_N, ROWS*4))
    assert specs == ((131072, 256), (32768 if cfg.large else 16384, 384))
    assert sha3_256(b"cs31/v1/anchor").digest() != sha3_256(b"cs31/v1/open").digest()
    tags = [1, 21, 5, 26, 9] + [11]*9 + [8, 27, 9] + [11]*5
    assert len(tags) == 22 and tags.count(9) == 2 and tags.count(11) == 14
    assert tuple(w//64 for _, w in specs) == (4, 6)
    assert all(w % 64 == 0 for _, w in specs)
    assert 4+1+1+8*3 == 30 and 30+1+25+8 == 64
    assert 30+32+1+1 == 64 and 56+8 == 64
    assert 32+8+24 == 64 and 1+55+8 == 64
    assert len({240, 0x8000, 0}) == 3 and 32+8+32 == 72
    levels = sum(n.bit_length() for n, _ in specs)
    B = 1 + sum(2*n-1 for n, _ in specs)
    assert (levels,B) == ((34,327679) if cfg.large else (33,294911))
    assert K*F(B,C) < F(1,2**109)
    return B


def compose(alpha, beta, xi, cfg):
    """Monotone upper bounds on the full interval 1 <= t <= K."""
    B = compression_targets(cfg)
    assert 1 <= K < min(C, V) and 2*K < C
    den = 1-F(K-1, V*C)
    assert 0 < den < 1
    # M+D+P+U <= t, D <= M, N <= P. Let R'=t-D and x=R'-M >= P+U.
    # binom(M,2)+M*x = binom(R',2)-binom(x,2).
    # Add P(P+1)/(2*C*den), using P<=x<=R', and M*B/C <= R'*B/C.
    a = F(K+1, 2*C)/den + F(B, C)
    b = xi*F(1+H*K, C)
    assert K*a < F(1, 2)+F(1, 2**92) and K*b < F("1e-14")
    assert K*beta < F("0.0001")
    # Divide by t. The charge is affine in d=D/t in [0,1/2]:
    # alpha*d + (beta+b)*(1-2*d) + a*(1-d). Check both endpoints.
    joint = K*max(beta+b+a, (alpha+a)/2)
    acap, bcap = F("0.54268"), F("0.0001")
    assert K*alpha <= acap and K*beta <= bcap
    rounded = max(bcap+K*(b+a), (acap+K*a)/2)
    cap = F("0.521338") if not cfg.six else F("0.500100" if cfg.large else "0.502224")
    assert joint < cap and joint <= rounded < F("0.522") < 1
    print("  b_K x K, (a_K x K - 1/2), joint x K:",
          *(f"{float(x):.13g}" for x in (K*b, K*a-F(1, 2), joint)))
    return joint


def frame_size(m,bits):
    return (m*bits+7)//8


def pack(values,bits,p):
    assert bits in (31,32) and p<2**bits
    if any(v<0 or v>=p for v in values):
        raise ValueError("noncanonical input")
    return sum(v<<(bits*i) for i,v in enumerate(values)).to_bytes(frame_size(len(values),bits),'little')


def unpack(frame,m,bits,p):
    if len(frame)!=frame_size(m,bits):
        raise ValueError("wrong frame size")
    x = int.from_bytes(frame,'little')
    if x>>(m*bits):
        raise ValueError("nonzero high padding bits")
    result=[(x>>(i*bits))&((1<<bits)-1) for i in range(m)]
    if any(v>=p for v in result):
        raise ValueError("noncanonical input")
    return result


@lru_cache(None)
def codec(m,bits,p):
    # Independent round trips and canonicality tests for each frame size.
    vals=([0,p-1,1,2**30]*ceil(F(m,4)))[:m]
    data=pack(vals,bits,p)
    assert unpack(data,m,bits,p)==vals
    assert pack(unpack(data,m,bits,p),32,p)==b''.join(v.to_bytes(4,'little') for v in vals)
    bad=[data[:-1],data+bytes(1),p.to_bytes(len(data),'little')]
    for bit in range(m*bits,8*len(data)):
        bad.append((int.from_bytes(data,'little')|(1<<bit)).to_bytes(len(data),'little'))
    for b in bad:
        try:
            unpack(b,m,bits,p)
        except ValueError:
            continue
        raise AssertionError("malformed frame accepted")


@lru_cache(None)
def proof_path(n,s,width):
    # head_wire also constructs concrete maximizing indices and checks
    # the number of siblings without charging public empty subtrees.
    return head_wire(n,s,width)


def wire(cfg,exact):
    n1,r,_,s1=cfg.tc
    n0=cfg.hc[0]
    m0=cfg.s0
    bits=cfg.bits
    # Commitment bytes are unchanged, including the two 24-byte anchors.
    cm=80
    slots=(4*32*6,TAIL_K+r,HEIGHT*6,TAIL_K+5*MU,2*6,64,ROWS)
    claims,first,h,second,quadratic,w0,w1=(frame_size(m,bits) for m in slots)
    for _,p,*_ in FIELDS:
        for m in slots:
            codec(m,bits,p)
    fixed=cm+32+16+claims+first+h+second+14*quadratic
    if cfg.raw:
        assert (claims,h,second,quadratic,w0,w1)==(3072,768,4736,48,256,384)
        assert first==(5532 if cfg.large else 5180)
    else:
        assert (claims,h,second,quadratic,w0,w1)==(2976,744,4588,47,248,372)
        assert first==(5360 if cfg.large else 5019)
    mean0,peak0=proof_path(n0,m0,w0)
    mean1,peak1=proof_path(n1,s1,w1)
    mean=fixed+mean0+mean1
    maximum=fixed+peak0+peak1
    assert (fixed,maximum,int(mean*10**6))==WIRE[cfg.six,cfg.large,cfg.raw]
    assert mean<maximum<86*1024
    print('  fixed, path0, path1, maximum, expected B (incl. 80 B commitment)',
          fixed,peak0,peak1,maximum,f'{float(mean):.9f}')
    print('  maximum, expected KiB', f'{maximum/1024:.9f}', f'{float(mean/1024):.9f}')
    if exact:
        print('  exact expected bytes',mean)
    return mean,maximum


def audit(cfg,exact=False):
    print('profile',cfg.hc[0],cfg.tc[0],cfg.bits,'bits')
    wire(cfg,exact)
    for label,p,nr,cubic,generator in FIELDS:
        print(label,p)
        tower(p,nr,cubic,generator)
        anc,proj=head(p,generator,cfg.six)
        z,zeta=tail(p,cfg.tc)
        beta=max(anc,proj,z,zeta,F(2,p**6))
        print('  K*anchor, K*projection, K*beta, z, zeta',
              *(f'{float(x):.14g}' for x in (K*anc,K*proj,K*beta,z,zeta)))
        alpha,xi=gate_charges(p,cfg)
        compose(alpha,beta,xi,cfg)
    print('PASS Both fields: shared ideal model < 0.522 t/2^128, total < 86 KiB')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable assertions for the certificate")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--six',action='store_true')
    parser.add_argument('--large-tail',action='store_true')
    parser.add_argument('--raw32',action='store_true')
    parser.add_argument('--exact',action='store_true',help='show exact rational mean bytes')
    parser.add_argument('--all',action='store_true',help='check the full product of eight profiles')
    args=parser.parse_args()
    if args.all and (args.six or args.large_tail or args.raw32):
        parser.error('--all is exclusive with profile switches')
    profiles=(product((False,True),repeat=3) if args.all
              else [(args.six,args.large_tail,args.raw32)])
    for flags in profiles:
        audit(Profile(*flags),args.exact)

