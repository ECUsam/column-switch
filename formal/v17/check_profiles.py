"""Reproduce the 8 ratios independently of Lean, with optional source comparison."""
from fractions import Fraction as R
from pathlib import Path
from math import comb
from zipfile import ZipFile
import ast, argparse, re, csv, sys

root = Path(__file__).resolve().parent
args = argparse.ArgumentParser()
args.add_argument("--paper", type=Path, help="path to the revised paper source zip")
arg = args.parse_args()
text = (root / "Profiles.lean").read_text(encoding="utf8")

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def constant(x):
    if isinstance(x, ast.Constant) and type(x.value) is int:
        return x.value
    if isinstance(x, ast.BinOp) and isinstance(x.op, ast.Pow):
        return constant(x.left) ** constant(x.right)
    if isinstance(x, ast.BinOp) and isinstance(x.op, ast.Mult):
        return constant(x.left) * constant(x.right)
    raise ValueError("expected a numeric expression")

m = 7 * 2**53
primes = {"baby": 2013265921, "koala": 2130706433}
require("Fits (p^2) (p^6) n T L a b (7*2^53)" in text, "different packed convention")
reference = None
if arg.paper:
    with ZipFile(arg.paper) as archive:
        source = archive.read("audit/anchor_audit.py").decode("utf-8-sig")
    tree = ast.parse(source)
    assignments = {s.targets[0].id:s.value for s in tree.body if isinstance(s, ast.Assign)
                   and isinstance(s.targets[0], ast.Name)}
    require(constant(assignments["m"]) == m, "parameter m changed")
    reference = {}
    for row in assignments["heads"].elts:
        name, n, _, T, L, a, b = row.elts
        reference[ast.literal_eval(name)] = tuple(map(constant, (n,T,L,a,b)))
    field_loop = next(node for node in tree.body if isinstance(node,ast.For)
                      and ast.unparse(node.target).replace(" ","") in ("(p,d,c)", "p,d,c"))
    require({constant(e.elts[0]) for e in field_loop.iter.elts} == set(primes.values()),
            "field moduli changed")

pattern = r"^theorem (baby|koala)(\w+) : packed (\d+) \(2\^(\d+)\) (\d+) (\d+) (\d+) (\d+) :="
rows = re.findall(pattern, text, re.M)
require(len(rows) == 8, "expected exactly eight certificates")
seen = set()

def display(x):
    # Round strictly upwards or to the exact grid point, never downwards.
    scale = 10**12
    v = -((-x.numerator * scale) // x.denominator)
    return f"{v // scale}.{v % scale:012d}"

out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["field","head","p","a","b","n","T","L","J","m",
              "anchor_x2^128_ceil","projection_x2^128_ceil","joint_x2^128_ceil"])
for prefix, name, *rest in rows:
    p, k, T, L, a, b = map(int,rest)
    n = 2**k
    require(primes[prefix] == p, "unexpected p")
    if reference is not None:
        require(reference[name] == (n,T,L,a,b), "head parameters changed")
    seen.add((prefix, name))
    q, Q = p*p, p**6
    sigma = R(q-n+T, q)
    J = L // sigma
    A = L*q / sigma
    require(q>L and Q==q**3 and 0<T<=n<m and sigma>0, "domain")
    anchor = R((a+b)*comb(J,2),Q) + b*A**3/(Q*m*(m-1)*(m-n))
    projection = R(2*J+m,Q) + L/(sigma*q**4) + 2*A/Q**2
    joint = anchor+projection
    require(2**128*joint < R(652,1000), "combined bound")
    out.writerow([{"baby":"BabyBear","koala":"KoalaBear"}[prefix],name,p,a,b,n,T,L,J,m,
                  *[display(x*2**128) for x in (anchor,projection,joint)]])
require(seen == {(p,h) for p in primes for h in ("Fast","Block","Swift","Dense16")},
        "missing or duplicate profile")
