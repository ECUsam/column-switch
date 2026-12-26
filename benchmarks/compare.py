"""Replay the local bounds in section 4.2 and the historical automatic-rate comparisons.

See rates/audit.py for the Rev. 11.2 automatic and fixed schedules.
All inputs come from the public parameter certificates and timing panels.
Ratios are formed per input before taking medians. Hosts are never pooled.
"""
import csv
from fractions import Fraction as F
from math import comb, log2
from pathlib import Path
from statistics import median

from certificates.v4.head_check import CASES, FIELDS, K_HEAD


HERE = Path(__file__).resolve().parent


def require(test, label):
    if not test:
        raise ValueError(label)


def local():
    """Keep the table, threshold, projection field and two anchors fixed."""
    p = FIELDS[0][0]  # BabyBear
    q, Q = p**2, p**6
    n, T, L, mult, deriv, jet, _, _, bz = CASES["dkt8"]
    m = 2**40
    degree = K_HEAD - 1
    lam = F(n - degree, T - degree)
    require(p > max(degree, deriv, jet, bz, mult), "characteristic")
    require(4 * degree * lam * jet * deriv + 2 * jet * deriv + jet <= L, "list")
    sigma = 1 - F(n - T, q)
    J, cap = int(L / sigma), L * q / sigma
    pair = comb(J, 2) * F(19, Q)**2
    common = pair + F(2 * J, Q)
    mass = common + L * q / (sigma * Q)

    # DKT, 2 Nov 2026, Theorem 5.2 (41), then Corollary 6.3 over E.
    b, h = jet * (2 * deriv + 1), bz * (2 * deriv + 1)
    exc = ((2*b-1)*h + lam*(h+b+4*degree*b*h) + (n-degree-1)*b
           + (48*degree**2*bz+16*degree)*lam**2*jet*deriv
           + 8*degree*(n-degree-1)*lam*jet*deriv)
    affine = common + exc / (Q - 1)

    # Only the rank-one concurrency estimate changes in the BEEP comparison.
    direct = cap**3 * F(14, Q)**2 / (m * (m - 1) * (m - n))
    cut, N = m // 2, max(2, 1 + n - T)
    require(m % 2 == 0 and cut > N and q > m + 1, "line restriction")
    retained = 1 - F(m + 1, q)
    line = (q*L)**3 * F(14, Q)**2 / (retained * cut * (cut - 1) * (cut - N))
    proj = F(2 * J + m, Q) + L / (sigma * q**4) + 2 * cap / Q**2
    anchored, via_line = pair + direct + proj, pair + line + proj

    print("Local bounds for BabyBear Standard (-log2, no change of protocol)")
    for name, x, expected in [
        ("Mass", mass, "80.72"), ("DKT", affine, "103.66"),
        ("Direct", anchored, "141.44"), ("BEEP rank-one substitution", via_line, "141.44"),
    ]:
        value = -log2(x)
        print("  %-34s %.8f" % (name, value))
        require(f"{value:.2f}" == expected, name)
    print("Rank-one incidence terms alone (direct, via BEEP): %.8f %.8f" %
          (-log2(direct), -log2(line)))


def read(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def panel(tokyo):
    path = HERE / ("tokyo" if tokyo else "first/local")
    labels = ["J8", "C2"] if tokyo else [
        f"{rate}-{schedule}" for rate in ("J2", "J4", "J8", "C2") for schedule in ("53", "4")]
    data = read(path / "raw.csv")
    n = 48 if tokyo else 20
    print("Tokyo, automatic rates only, 48 seeds, repeated mean" if tokyo else
          "Historical Windows study, automatic rates only, 20 seeds, first invocation")
    require(len(data) == (576 if tokyo else 400), "record count")
    total = [0, 0, 0]
    require({r["field"] for r in data} == {"baby", "koala"}, "field names")
    for pos, field in enumerate(("baby", "koala")):
        rows = [x for x in data if x["field"] == field]
        idx = {(r["method"], int(r["seed"])): r for r in rows}
        require(len(idx) == len(rows), "duplicate pair key")
        seeds = list(range(72100, 72100+n))
        require(set(i for _, i in idx) == set(seeds), "unbalanced inputs")

        def get(c, i, j=0):
            # Metrics in order: proof generation, verification, bytes.
            r = idx[c, i]
            if j == 2:
                return int(r["proof_bytes"])
            if tokyo:
                return F(r[("prove_ms", "verify_ms")[j]])
            if j == 1:
                return int(r["first_ns"])
            return int(r["commit_ns"]) + int(r["open_ns"])

        def ratio(c):
            return median(F(get(c, i), get("v4", i)) for i in seeds)

        wins = [sum(get("v4", i, j) < min(get(c, i, j) for c in labels)
                    for i in seeds) for j in range(3)]
        expected = [48, 48, 48] if tokyo else [[20, 18, 20], [20, 20, 20]][pos]
        require(wins == expected, f"{field} strict wins")
        total = [x + y for x, y in zip(total, wins)]
        if tokyo:
            values = [float(ratio(c)) for c in labels]
            require([f"{v:.3f}" for v in values] ==
                    [["6.510","2.007"],["6.501","1.982"]][pos], "Tokyo paired ratios")
            print(" ", field, "J8 C2", *[f"{v:.5f}" for v in values])
        else:
            best = min((c for c in labels if c.startswith("J")),
                       key=lambda c: median(get(c,i) for i in seeds))
            require(best == "J2-53", "Johnson choice")
            adaptive = median(min(F(get(c,i), get("v4",i)) for c in labels) for i in seeds)
            values = [float(ratio(best)), float(adaptive)]
            print(" ", field, best, "per-input minimum", *[f"{v:.6f}" for v in values],
                  "wins", *wins)
            require([f"{v:.3f}" for v in values] ==
                    [["2.412","2.248"],["2.352","2.266"]][pos], "Windows paired ratios")
    print("  v4 strict wins against all measured WHIR choices (P, V, bytes)", *total)
    require(total == ([96,96,96] if tokyo else [40,38,40]), "paired comparisons")


if __name__ == "__main__":
    local()
    panel(tokyo=True)
    panel(tokyo=False)
