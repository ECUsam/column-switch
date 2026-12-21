"""Compose full three-table charges for one fixed profile. Python 3.11+ with assertions."""
from fractions import Fraction as F
from pathlib import Path
from contextlib import redirect_stdout
import re,io,csv
import wide_cert as w, diagonal_cert as d, dense_three as h
import candidate31 as c, moment as m

PROFILES={
 'swift': ('diag',(8,8,8),8192), 'dense16': ('dense',(16,16,16),8192)
}
def compose(p,name):
    kind,bases,last=PROFILES[name]
    ns=(65536,32768,last)
    q,Q=p*p,p**6
    s=[];zs=[];ds=[];ts=[];ls=[];fees=[];rates=[]
    setup={'dense':F(3,2**164),'diag':F(3,2**165),
           'rs':F(0),'paired':F(3,2**165)}[kind]
    for i,(k,n,b) in enumerate(zip(w.DIMS,ns,bases)):
        D=0
        if kind in ('paired','rs'):
            _,z,t,L,r=w.ROWS[n][b]
            assert r==w.check_row(p,i,n,b)[0]
        elif kind=='diag':
            z,t,L,r=d.check(p,n,b)
        else:
            z,D,t,L,r=h.check(p,n,b)
        s.append(r);zs.append(z);ds.append(D);ts.append(t);ls.append(L)
        assert 0<z<t<n and r>=28
        if i==0:
            N=c.N
            try:
                c.N=n
                fees.append(c.projection(q,Q,L,z,t,7*2**53))
            finally:c.N=N
        else:fees.append(c.folds((k,n,z,L,t,34),Q))
        rates.append(F(t-1,n)**r+(F(28,Q)+c.DELTA[1] if i<2 else 0))
    alpha=max(t*v/c.H for t,v in zip(w.GATES,rates))
    beta=max(F(2,Q),*fees)
    address=F(c.K+1,2*c.C)/(1-F(c.K-1,2**1600))
    terminal=max(rates)*F(1+c.H*c.K,c.C)
    scaled=c.K*(setup+max(alpha,beta+address+terminal))
    assert c.K*alpha<=F('0.874') and scaled<F('0.875020')
    mean,cap=[w.FIXED+sum(f(*x) for x in zip(ns,s,w.WIDTHS)) for f in (c.merkle_bytes,c.worst_tree_bytes)]
    if kind in ('paired','rs'):assert w.audit(p,bases,last)==(tuple(s),scaled,mean,cap)
    jet=c.FIXED_BYTES+sum(c.merkle_bytes(*x) for x in zip((131072,32768,8192,4096),(117,78,60,40),c.WIDTHS))
    if name in ('swift','diagonal','lift','wide','dense8','dense16'):assert mean<jet and cap<133304
    def triple(v):return '/'.join(map(str,v))
    return dict(p=p,profile=name,n=triple(ns),b=triple(bases),Z=triple(zs),D=triple(ds),T=triple(ts),
                L=triple(ls),draws=triple(s),scaled_alpha=round(float(c.K*alpha),12),
                scaled_beta=round(float(c.K*beta),12),scaled_total=round(float(scaled),12),
                expected_KiB=round(float(mean/1024),8),cap_B=cap)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    for p in m.P:
        for name in PROFILES:
            row=compose(p,name)
            print(row)
            assert row['draws']==('134/62/51' if name=='swift' else '115/57/47')
            assert row['cap_B']==(132104 if name=='swift' else 118888)
    print('PASS Swift and Dense16 on both primes')
