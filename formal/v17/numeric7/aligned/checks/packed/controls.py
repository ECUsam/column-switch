"""Compute full finite bounds for the three four-table RS controls."""
from fractions import Fraction as F
from math import comb,isqrt
import candidate31 as c
def run(p,ns,draws,cap):
    q,Q=p*p,p**6
    fees=[F(2,Q)]; rates=[];ts=[]
    gates=c.PROFILES['fast'][1]
    for i,(k,L,n,s) in enumerate(zip((32768,4096,512,64),(2530,2426,36458,3754),ns,draws)):
        root=pow(c.tower(p),(p-1)//n,p)
        assert (p-1)%n==0 and pow(root,n//2,p)==p-1
        z=k-1
        t=isqrt(n*z)+1
        while L*(t*t-n*z)<=n*(t-z):t+=1
        assert comb(L,2)<q and n>t>z
        ts.append(t)
        if i==0:
            N=c.N
            try:
                c.N=n
                fees.append(c.projection(q,Q,L,z,t,7*2**53))
            finally:c.N=N
        else:fees.append(c.folds((k,n,z,L,t,(0,34,34,27)[i]),Q))
        rates.append(F(t-1,n)**s+(F(28,Q)+c.DELTA[1] if i<3 else 0))
    alpha=max(g*e/c.H for g,e in zip(gates,rates))
    a=F(c.K+1,2*c.C)/(1-F(c.K-1,2**1600))
    b=max(rates)*F(1+c.H*c.K,c.C)
    beta=max(fees)
    assert min(draws[:3])>=28 and c.K*alpha<=F('0.874')
    scaled=c.K*max(alpha,beta+a+b)
    assert scaled<F('0.875020')
    assert c.FIXED_BYTES+sum(c.worst_tree_bytes(*t)for t in zip(ns,draws,c.WIDTHS))==cap
    print(p,ns,ts,draws,cap,float(scaled))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    for p in (2013265921,2130706433):
        run(p,(262144,32768,16384,8192),(78,78,48,35),115984)
        run(p,(524288,131072,32768,8192),(59,47,40,35),96720)
        run(p,(524288,131072,65536,32768),(59,47,35,27),94288)
    print('PASS 6 four-table RS controls')
