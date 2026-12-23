"""Validate every benchmark log and re-compute summary.csv and pairs.csv.

Usage: python stats.py results
Ratios are per-field and per-seed first, then median across the common seeds.
P95 is nearest rank on *per-process* measurements. For verification, those
measurements already average 21 serial checks of the same proof.
"""
import argparse
import csv
import json
from math import ceil
from pathlib import Path
from statistics import median

from bench import FIELDS, METHODS, ROOT, parse, require, schedule

METRICS = ("online_ms", "all_ms", "head_encode_ms", "head_tree_ms", "prove_ms", "commit_ms", "open_ms", "verify_ms", "proof_bytes",
           "setup_ms", "setup_prove_ms", "peak_MiB", "head_ms", "tail_encode_ms",
           "tail_tree_ms", "projection_ms", "transpose_ms", "direction_ms", "pow_ms",
           "pow_trials", "public_bytes")


def write(path, rows):
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def nearest_rank(xs, p):
    return sorted(xs)[ceil(len(xs)*p)-1]


def validate(out):
    env = json.loads((out/"environment.json").read_text(encoding="utf-8"))
    require(tuple(env["methods"]) == METHODS and env["workers"] == 8 and
            env["n"] == 2**20 and env["verify_reps"] == 21, "incompatible experiment")
    n, start = env["samples"], env["first"]
    require((n == 1 and env["smoke"]) or (n > 0 and n % 6 == 0), "invalid seed count")
    rows = []
    for field, seed, order in schedule(start, n):
        batch = []
        for slot, method in enumerate(order):
            log = out / "logs" / f"{field}-{seed}-{method}.log"
            batch.append(parse(log, field, seed, method, slot, env["verify_cpu"]))
        require(len({(r["fixture_sha256"],r["public_value"],r["edge"]) for r in batch}) == 1,
                f"fixture mismatch: {field} {seed}")
        rows.extend(batch)
    require(len(list((out/"logs").glob("*.log"))) == len(rows), "unexpected logs")
    require(all(a["time_ns"] < b["time_ns"] for a,b in zip(rows,rows[1:])), "timestamps out of order")
    with (out/"raw.csv").open(newline="", encoding="utf-8") as stream:
        stored = list(csv.DictReader(stream))
    require(len(rows) == len(stored), "batch incomplete")
    for row, raw in zip(rows, stored):
        require({k: str(v) for k,v in row.items()} == raw,
                f"row disagrees with log: {row['method']} {row['field']} {row['seed']}")
    return rows


def analyze(out, rows=None):
    if rows is None:
        rows = validate(out)
    summary, pairs = [], []
    for field in FIELDS:
        groups = {m: {r["seed"]:r for r in rows if r["method"]==m and r["field"]==field}
                  for m in METHODS}
        seeds = sorted(groups["eaa"])
        for method, group in groups.items():
            require(sorted(group)==seeds, f"unmatched {field} {method}")
            stats = {}
            for k in METRICS:
                vals = [float(r[k]) for r in group.values() if r[k] != ""]
                require(len(vals) in (0,len(seeds)), f"incomplete {field} {method} {k}")
                stats[k] = round(median(vals), 6) if vals else ""
                if k in ("prove_ms","verify_ms","setup_prove_ms","online_ms","all_ms"):
                    stats["p95_"+k] = round(nearest_rank(vals,0.95),6)
            stats["proof_KiB"] = round(stats["proof_bytes"]/1024,6)
            stats["max_proof_bytes"] = max(r["proof_bytes"] for r in group.values())
            stats["verify_over_075"] = sum(r["verify_ms"] > .75 for r in group.values())
            summary.append(dict(field=field,method=method,n=len(group),**stats))
            for variant in ("eaa","taylor","v4","hybrid"):
                if method==variant:
                    continue
                for k in METRICS:
                    if any(r[k]=="" for m in (method,variant) for r in groups[m].values()):
                        continue
                    values=[(float(group[s][k]),float(groups[variant][s][k])) for s in seeds]
                    if min(min(a,b) for a,b in values)<=0:
                        continue
                    ratios = [a/b for a,b in values]
                    pairs.append(dict(field=field,variant=variant,baseline=method,metric=k,
                                      n=len(ratios),
                                      median_baseline_over_variant=round(median(ratios),6),
                                      p25=round(nearest_rank(ratios,0.25),6),
                                      p75=round(nearest_rank(ratios,0.75),6),
                                      paired_reduction_pct=round(median(100*(a-b)/a for a,b in values),4),
                                      paired_delta=round(median(b-a for a,b in values),6),
                                      variant_wins=sum(a>b for a,b in values),
                                      ties=sum(a==b for a,b in values)))
    write(out/"summary.csv",summary)
    write(out/"pairs.csv",pairs)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path,nargs="?",default=ROOT/"results")
    analyze(cli.parse_args().out)


