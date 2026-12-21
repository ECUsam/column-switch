"""Exact A.2 direction comparison over the A.3 and A.4 profiles.

Run check_direction.py for direction.csv on stdout. Rank sieves original
and strong each use product = prod(m+h)/Q^t and power = ((m+1)/Q)^t.
Probability and V0 displays round up to 14 significant digits. The integer
sum column instead rounds each weighted contribution up in 10^-24 units
before adding. Strict comparisons use the underlying rational bounds.

With --compare, evaluate SharpEntry.budget on all distinct inputs using
the compiled Lean modules. No comparison result supplies a proof fact.
"""
import argparse
import csv
from fractions import Fraction as F
from functools import cache
import hashlib
from math import prod
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_prefix import (
    DELTA, FIELDS, SCALE, ceiling, check, probabilities, scientific, witnesses,
)


@cache
def power(t, Q, packed, strong):
    """Keep the witnesses and thresholds fixed and change the direction factor."""
    c = F(t.n - t.Z, t.T - t.Z)
    scale = F(1) if not packed else F(5, 512) if t.k == 64 else F(1, 128)
    base = F(8 * t.k + 1, Q)
    values = []
    for a, step, exp, end in ((4, 2**52, 1, 2**60),
                              (3, 2**51, 1, 2**60),
                              (3, 2**44, 3, 3 * 2**61)):
        J = t.R + a
        thresholds = [scale * step * v**exp for v in range(J)] + [scale * end]
        check(all(x.denominator == 1 for x in thresholds), "threshold integrality")
        s = list(map(int, thresholds))
        check(all(x < y for x, y in zip(s, s[1:])), "threshold order")
        p = F(0)
        for j in range(2, J + 1):
            count, _ = witnesses(t, Q, s, j, c, strong)
            p += base**max(j-a, 0) * count / prod(s[j] - u for u in s[:j])
        values.append(p)
    return tuple(values)


def weighted(p):
    return tuple(x / prod(DELTA[:i+2]) for i, x in enumerate(p))


def inputs():
    for field, prime, degree, profiles in FIELDS:
        for name, tails in profiles:
            for i, t in enumerate(tails, 1):
                yield field, name, i, prime, degree, t


def rows():
    for field, name, i, prime, degree, t in inputs():
        row = dict(field=field, profile=name, tail=i, prime=prime,
                   extension_degree=degree, **t._asdict())
        Q, packed = prime**degree, degree == 6
        for strong, sieve in ((False, "original"), (True, "strong")):
            old, _ = probabilities(t, Q, packed, strong)
            new = power(t, Q, packed, strong)
            check(all(0 < b < a < 1 for a, b in zip(old, new, strict=True)),
                  ("direction improvement", field, name, i, sieve))
            for method, p in (("product", old), ("power", new)):
                tag = f"{sieve}_{method}_"
                for j, x in enumerate(p, 1):
                    row[tag + f"p{j}_ceil"] = scientific(x)
                w = weighted(p)
                units = sum(ceiling(x * SCALE) for x in w)
                check(sum(w) <= F(units, SCALE) < 1, ("budget", field, name, i, tag))
                row[tag + "V0_bound_ceil"] = scientific(sum(w))
                row[tag + "sum_ceil_x1e24"] = units
        yield row


def compare(env):
    """Compare 222 exact rationals using the same interface as check_fit.py."""
    calls, expected, seen = [], [], set()
    for field, _, _, prime, degree, t in inputs():
        if (field, t) in seen:
            continue
        seen.add((field, t))
        Q, packed = prime**degree, degree == 6
        for strong in (False, True):
            args = (strong, packed, Q, t.n, t.Z, t.T, t.L, 8*t.k, t.R, t.k)
            calls.append("  emit " + " ".join(str(x).lower() for x in args))
            expected.extend(power(t, Q, packed, strong))
    check(len(seen) == 37 and len(expected) == 222, "comparison coverage")
    code = """import SharpEntry

def emit (strong packed : Bool) (Q n Z T L m R k : Nat) : IO Unit := do
  for i in [1,2,3] do
    let x := CST2.SharpEntry.budget strong packed Q n Z T L m R k i
    IO.println (toString x.num ++ "/" ++ toString x.den)

#eval do
""" + "\n".join(calls) + "\n"
    with tempfile.TemporaryDirectory(prefix="cst2-direction-") as d:
        Path(d, "Compare.lean").write_text(code, encoding="utf8")
        result = subprocess.run(["lean", "-j", "1", "-DwarningAsError=true", "Compare.lean"],
                                env=env, cwd=d, text=True, encoding="utf8",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError("Lean evaluation failed\n" + result.stdout[:1600])
    lines = result.stdout.splitlines()
    check(len(lines) == len(expected), ("comparison size", len(lines)))
    # Compare canonical fractions as strings, even for very large denominators.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(100000)
    for i, (actual, x) in enumerate(zip(lines, expected, strict=True)):
        check(actual == f"{x.numerator}/{x.denominator}", (calls[i//3], "fold", i%3+1))
    print("PASS SharpEntry.budget, 37 field/tail tuples, 2 rank sieves, 3 folds,",
          "222 exact rational equalities")
    print("SHA256 of reduced fractions", hashlib.sha256(("\n".join(lines)+"\n").encode()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", help="run the Lean comparison only")
    if parser.parse_args().compare:
        compare(dict(os.environ))
    else:
        data = list(rows())
        check(len(data) == 52 and power.cache_info().currsize == 2*37, "table coverage")
        writer = csv.DictWriter(sys.stdout, fieldnames=data[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)
