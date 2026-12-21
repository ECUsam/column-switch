"""Compare all 222 exact Lean witness sums with independent Python fractions.

Run after building AppendixA3, using a LEAN_PATH that contains its interfaces,
or use verify.py --compare to run the comparison inside its clean build.
#eval is a regression test only. No output is imported into a Lean proof.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import os
import subprocess
import sys
import tempfile

from check_prefix import FIELDS, probabilities


def compare(env):
    rows = []
    expected = []
    seen = set()
    for field, prime, degree, profiles in FIELDS:
        for name, tails in profiles:
            for t in tails:
                if (field, t) in seen:
                    continue
                seen.add((field, t))
                Q, packed = prime**degree, degree == 6
                for strong in [False, True]:
                    p, _ = probabilities(t, Q, packed, strong)
                    args = (strong, packed, Q, t.n, t.Z, t.T, t.L, 8*t.k, t.R, t.k)
                    a = " ".join(str(x).lower() for x in args)
                    rows.append("  emit " + a)
                    expected.extend(p)
    if len(seen) != 37 or len(expected) != 222:
        raise RuntimeError('unexpected coverage')
    code = """import AppendixA3

def emit (strong packed : Bool) (Q n Z T L m R k : Nat) : IO Unit := do
  for i in [1,2,3] do
    let x := CST2.AppendixA3.budget strong packed Q n Z T L m R k i
    IO.println (toString x.num ++ "/" ++ toString x.den)

#eval do
""" + "\n".join(rows) + "\n"
    with tempfile.TemporaryDirectory(prefix="cst2-compare-") as d:
        Path(d, "Compare.lean").write_text(code, encoding="utf8")
        r = subprocess.run(["lean", "-j", "1", "-DwarningAsError=true", "Compare.lean"],
                           env=env, cwd=d, text=True, encoding="utf8",
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        raise RuntimeError("Lean evaluation failed\n" + r.stdout[:1800])
    # The locally computed denominators may exceed Python's default conversion limit.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(100000)
    out = r.stdout.splitlines()
    if len(out) != len(expected):
        raise RuntimeError(f"expected {len(expected)} results, got {len(out)}")
    for i, (a, b) in enumerate(zip(out, expected, strict=True)):
        if Fraction(a) != b:
            raise RuntimeError(f"{rows[i // 3]}, fold {i % 3 + 1} differs")
    print("PASS 37 field/tail tuples, 2 rank cutoffs, 3 folds, 222 exact rational equalities")
    print("SHA256 of reduced fractions", hashlib.sha256(("\n".join(out)+"\n").encode()).hexdigest())


if __name__ == "__main__":
    compare(dict(os.environ))
