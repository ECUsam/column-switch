"""Balanced, single-host comparison of the four supported Simple schedules."""
import argparse
import csv
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys

from check import expected_kib, gate_check, profile

NAMES = ("low512", "p79", "base", "p78")
FIELDS = ("setup_ms commit_ms open_ms total_ms public_eval_ms first_verify_ms "
          "avg_verify_ms all_bytes pow_trials pow_ns config_id proof_hash").split()
HERE = Path(__file__).resolve().parent
EXE = HERE.parent / "target/release" / ("column-bench.exe" if os.name == "nt" else "column-bench")


def run(exe, seed, name, reps):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("COL_", "CS_"))}
    env.update(COL_THREADS="8", COL_HASH="sha256", COL_DIGEST="1", COL_FULL_PROBE="0",
               COL_SPLIT="4", COL_PROFILE=profile(name), COL_HEAD_D="0")
    if name == "low512":
        env.update(CS_BASE="512", CS_DEG="6")
    out = subprocess.check_output([exe, "reuse", "4", "1", str(seed), str(reps),
                                   "r32p", "compact", "1", "20", "sc"], env=env, text=True)
    fields = dict(re.findall(r"\b(\w+)=([^\s]+)", out))
    receipts = re.findall(r"challenge=([0-9a-f]+) threshold=\d+ nonce=(\d+)", out)
    gate_check(name, [v[0] for v in receipts], [int(v[1]) for v in receipts], int(fields["pow_trials"]))
    if any(fields[k] != v for k, v in dict(result="7340025", tamper="rejected", threads="8",
            wire="4", seed=str(seed), verify_reps=str(reps), b3="false").items()):
        raise ValueError("unexpected measurement configuration")
    return [name, seed, reps] + [fields[k] for k in FIELDS]


def summarize(path):
    with path.open(encoding="utf-8-sig") as f:
        rows = list(csv.DictReader(f))
    data = {n: {int(r["seed"]): r for r in rows if r["name"] == n} for n in NAMES}
    if not rows or any(g.keys() != data[NAMES[0]].keys() or len(g)*4 != len(rows) for g in data.values()):
        raise ValueError("incomplete or duplicate batch")
    costs = {}
    for name, g in data.items():
        def met(k):
            return median(float(r[k]) for r in g.values())
        p, v = met("total_ms"), met("avg_verify_ms")
        size = float(expected_kib(profile(name)))
        costs[name] = (p, v, size)
        net = median(float(r["total_ms"])-float(r["pow_ns"])/1e6 for r in g.values())
        cold = median(float(r["total_ms"])+float(r["setup_ms"]) for r in g.values())
        fits = sum(int(r["all_bytes"]) <= 98304 for r in g.values())
        print(f"{name:7} P={p:.3f} V={v:.4f} expected={size:.4f} setup={met('setup_ms'):.3f} setup+P={cold:.3f} net={net:.3f} <=96={fits}/{len(g)}")
    print("Nondominated medians:", [n for n, v in costs.items() if not any(
        w != v and all(a <= b for a, b in zip(w, v)) for w in costs.values())])
    for count in (1, 10, 50, 100, 150, 200, 500):
        print("checks", count, "median of P + checks V",
              {n: round(median(float(x["total_ms"])+count*float(x["avg_verify_ms"]) for x in g.values()), 2)
               for n, g in data.items()})


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--exe", type=Path, default=EXE)
    p.add_argument("--start", type=int, default=2600)
    p.add_argument("--count", type=int, default=24)
    p.add_argument("--reps", type=int, default=30)
    p.add_argument("--summary", type=Path)
    args = p.parse_args()
    if args.summary:
        summarize(args.summary)
    else:
        if args.count <= 0 or args.count % 8 or args.reps < 1:
            p.error("need a positive multiple of 8 seeds and positive reps")
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(["name", "seed", "reps"] + FIELDS)
        for i in range(args.count):
            j = i % 4
            names = NAMES[j:] + NAMES[:j]
            for name in names if i % 8 < 4 else reversed(names):
                writer.writerow(run(args.exe.resolve(), args.start+i, name, args.reps))
                sys.stdout.flush()
