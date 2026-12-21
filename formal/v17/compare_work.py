"""Compare the nine Table 4 profiles against WorkNumbers.lean.

The two marked sections preserve the arithmetic source of audit/b_audit.py.
Optional --paper compares those sections to Column_Switch_Revised.zip.
Only text is read from the supplied archive. No code from it is executed.
This comparison supplies no premise to Lean's kernel check.
"""
import argparse
import hashlib
import os
import subprocess
import tempfile
import zipfile
from fractions import Fraction as F
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")

# BEGIN PARAMETERS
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
# END PARAMETERS


# BEGIN FEES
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
# END FEES
    # Only Table 4 profiles. The Indexed extension and timing controls are excluded.
    def cap(lo, hi):
        zeta = F(hi - 1, V * C)
        a = F(hi + 1, 2 * C) / (1 - zeta)
        b = max(etas) * F(1 + H * hi, C)
        return K * (F(pset, lo) + max(alpha, beta + a + b))
    return list(map(F, [q, Q, m, J, A, sigma, anc, proj, pset, max(etas),
                        alpha, beta, cap(1, K), cap(1, K//2), cap(K//2 + 1, K),
                        *etas, *fees]))


def validate_source(paper):
    with zipfile.ZipFile(paper) as z:
        src = z.read("audit/b_audit.py").decode("utf-8-sig").replace("\r\n", "\n")
    local = Path(__file__).read_text(encoding="utf8")
    for section in ("PARAMETERS", "FEES"):
        part = local.split("# BEGIN " + section + "\n", 1)[1].split("# END " + section, 1)[0]
        if part not in src:
            raise RuntimeError("Paper audit has different " + section.lower())


def compare(env, paper=None):
    if paper is not None:
        validate_source(paper)
    expected = []
    for name in ("p79", "Fast", "Block", "Swift", "Dense16"):
        for prime in ((p0,) if name == "p79" else primes):
            expected.extend(audit(name, prime))
    lean = """import WorkNumbers
open CST2.WorkBudget CST2.WorkNumbers
#eval do
  for (r : Profile) in profiles do
    let cap := fun (l u : Nat) => cost l u r.setup (alpha r) (beta r) (xi r)
    let params : List ℚ := [q r,Q r,m r,J r,A r,σ r,anc r,proj r,r.setup,xi r,alpha r,beta r,
        cap 1 (2^128),cap 1 (2^127),cap (2^127+1) (2^128)]
    let fixed : List ℚ := [anc r,proj r,1/Q r,2/Q r]
    for x in params ++ (etas r).map Prod.fst ++ fixed ++ (r.middle ++ [r.last]).flatMap (fees r) do
      IO.println (toString x.num ++ "/" ++ toString x.den)
"""
    with tempfile.TemporaryDirectory(prefix="cst2work-") as tmp:
        Path(tmp, "Compare.lean").write_text(lean, encoding="utf8")
        result = subprocess.run(["lean", "-j", "1", "-DwarningAsError=true", "Compare.lean"],
                                cwd=tmp, env=env, text=True, encoding="utf8",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError("Lean evaluation failed\n" + result.stdout[:2000])
    vals = result.stdout.strip().splitlines()
    if len(vals) != 295 or len(expected) != len(vals):
        raise RuntimeError(("comparison coverage", len(vals), len(expected)))
    for i, (actual, x) in enumerate(zip(vals, expected, strict=True)):
        if actual != f"{x.numerator}/{x.denominator}":
            raise RuntimeError(("rational mismatch", i, actual, x))
    print("PASS 295 exact rational equalities across 9 Table 4 profiles")
    print("SHA256 of reduced fractions", hashlib.sha256(("\n".join(vals)+"\n").encode()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, help="optional Column_Switch_Revised.zip")
    args = parser.parse_args()
    compare(dict(os.environ), args.paper)
