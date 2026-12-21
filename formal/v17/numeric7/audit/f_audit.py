"""Independent boundary checks for Appendix F. No external dependencies.

This program does not import envelope_check.py. It checks the displayed
Goldilocks witnesses and independently enumerates the packed envelope.
Run with Python 3.12 and enabled assertions.
"""
from fractions import Fraction as Rat
from itertools import product
from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions.")

KiB = 1024
MiB = 1024 * KiB
K = (32768, 4096, 512, 64)
PAYLOAD = (128, 192, 192, 192)
WIRE = (128, 192, 192, 168)
G = (7611029118408539, 3948581153541897, 60930215699414710, 42407328622253156)
CAP = 94528
FIXED = 4*(32+8) + 24*(1+3*16+24+64+12)


def occupied(h, s):
    m = 1 << h
    return m * (1 - Rat(m-1, m)**s)


def path(h, s):
    # The expected sibling count telescopes to 1 + sum(A_0,...,A_{h-1}) - A_h.
    return 32 * (1 + sum(occupied(i, s) for i in range(h)) - occupied(h, s))


def gold():
    config = [(18,79,256), (15,55,192), (14,28,192), (13,19,192)]
    assert 2*sum(w << h for h,s,w in config) == 149*MiB
    c = 4072 + sum(w*occupied(h,s) + path(h,s) for h,s,w in config)
    assert 98157 < c < 98158
    for p, expected in [(18,123647), (20,122260)]:
        d, volume, cost = 20, 0, 0
        for f, r in [(5,3), (3,3), (3,5), (3,6), (0,2)]:
            factor = Rat(441,400 << r)
            budget = Rat(1,1 << (2*(129-p)))
            s = next(i for i in range(1,1025) if factor**i <= budget)
            assert factor**(s-1) > budget
            width = 8 if d == 20 else 24
            volume += width << (d+r)
            d -= f
            cost += (width << f)*s + path(d+r,s)
        cost += 24 << d
        assert volume == 77338624 and expected < cost < expected+1
        print('F.1 standard witness',p,'volume B',volume,'cost floor B',expected)


def bill(i, h, s):
    # Sum each level of siblings directly, without the closed form.
    assert s >= 1
    width = WIRE[i]
    active = 1
    hashes = 0
    for j in range(1,h+1):
        nxt = min(1 << j, s)
        hashes += 2*active - nxt
        active = nxt
    return width*active + 32*hashes


def charge(i, h, s):
    n = 1 << h
    if s >= n:
        return Rat(0)  # relaxation, not the actual with-replacement probability
    a = isqrt(n*(K[i]-1))
    return Rat(a**s << 128, 1 << (h*s))


def draws(i, h, cap):
    # Binary search uses only integer cross-products. For rate one,
    # even the last pre-saturation value is too costly by (1-1/n)^n >= 1/4.
    n = 1 << h
    z = n*(K[i]-1)
    a = isqrt(z)
    assert a*a <= z < (a+1)**2
    if n == K[i]:
        assert a == n-1 and cap < 2**126 and charge(i,h,n) == 0
        return n
    lo, hi = 0, min(n,512)
    def fits(s):
        if s >= n:
            return True
        return ((a**s * cap.denominator) << 128) <= (cap.numerator << (s*h))
    assert not fits(lo) and fits(hi)
    while hi - lo > 1:
        mid = (hi + lo)//2
        if fits(mid):
            hi = mid
        else:
            lo = mid
    assert charge(i,h,hi) <= cap < charge(i,h,hi-1)
    return hi


def volume(hs):
    return sum(w << h for w,h in zip(PAYLOAD,hs))


def cost(hs,ss):
    return FIXED + sum(bill(i,h,s) for i,(h,s) in enumerate(zip(hs,ss)))


def total(hs,ss):
    return sum(charge(i,h,s) for i,(h,s) in enumerate(zip(hs,ss)))


def packed():
    assert FIXED == 3736
    budgets = [Rat(2**64,g) for g in G]
    assert Rat(7833167,1000) < sum(budgets) < Rat(7833168,1000)
    heights = [[h for h in range(28) if (1<<h)>=k and w<<h<128*MiB]
               for k,w in zip(K,PAYLOAD)]
    assert list(map(len,heights)) == [5,8,11,14]
    fixed = {}
    relaxed = {}
    for i,H in enumerate(heights):
        for h in H:
            fixed[i,h] = draws(i,h,budgets[i])
            relaxed[i,h] = draws(i,h,Rat(7834))
    feasible, loose = [], []
    for hs in product(*heights):
        vol = volume(hs)
        if all(1<<h > k for k,h in zip(K,hs)):
            ss = tuple(fixed[i,h] for i,h in enumerate(hs))
            if cost(hs,ss)<=CAP:
                feasible.append((vol,cost(hs,ss),hs,ss))
        ss = tuple(relaxed[i,h] for i,h in enumerate(hs))
        loose.append((vol,cost(hs,ss),hs,ss))
    assert len(loose)==6160
    assert min(feasible) == (106*MiB,94288,(19,17,16,15),(59,47,35,27))
    hs,ss = min(feasible)[2:]
    assert [isqrt((k-1)<<h) for k,h in zip(K,hs)] == [131069,23167,5786,1436]
    # The actual list thresholds in the separate full certificate may be larger.
    for h,k,L,t in zip(hs,K,(2530,2426,36458,3754),(131148,23190,5788,1441)):
        n = 1<<h
        cert = lambda u: L*(u*u-n*(k-1)) > n*(u-k+1)
        assert cert(t) and not cert(t-1)
    assert min(c for v,c,_,_ in loose if 2*v<=85*MiB) == 110392
    assert min(v for v,c,_,_ in loose if c<=CAP) == 88*MiB+12*KiB
    for strict,limit,hs,ss,spare,increments,lower,witness,ws,wc,wfloor in (
        (True,100*MiB,(19,17,15,14),(58,47,39,29),96,
         [512,512,448,424],10652,(19,17,15,15),(59,47,39,26),94504,6058),
        (False,91*MiB+12*KiB,(19,16,16,6),(58,58,33,64),520,
         [512,480,480],8635,(19,17,14,6),(58,47,47,64),93944,6900)):
        below = [(h,s,CAP-c) for v,c,h,s in loose if c<=CAP and v<limit
                 and (not strict or all(1<<j > k for j,k in zip(h,K)))]
        assert below == [(hs,ss,spare)]
        extra = [bill(i,h,s+1)-bill(i,h,s)
                 for i,(h,s) in enumerate(zip(hs,ss)) if s<1<<h]
        assert extra == increments
        # Each extra draw before saturation costs at least w_i - 32.
        candidates = []
        for delta in product(range(1+spare//min(w-32 for w in WIRE)),repeat=4):
            ns = tuple(x+y for x,y in zip(ss,delta))
            if all(s<=1<<h for s,h in zip(ns,hs)) and cost(hs,ns)<=CAP:
                candidates.append((total(hs,ns),ns))
        val, best = min(candidates)
        assert len(candidates)==(1 if strict else 4)
        assert best==(ss if strict else (58,58,34,64))
        assert 7834 < lower < val < lower+1
        assert volume(witness)==limit and cost(witness,ws)==wc<=CAP
        assert wfloor < total(witness,ws) < wfloor+1 <= 7834
        print('F.2 positive redundancy',strict,'survivor',hs,'best',best,
              'charge floor',lower,'tight relaxed volume KiB',limit//KiB)
    assert volume((18,15,14,13)) == 85*MiB//2
    assert cost((18,15,14,13),(78,58,30,21)) == CAP
    print('F.2 fixed thresholds',len(loose),'tuples, minimum MiB',min(feasible)[0]//MiB)


if __name__ == '__main__':
    gold()
    packed()
    print('PASS Appendix F independent checks')
