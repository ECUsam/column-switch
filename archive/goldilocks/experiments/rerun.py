"""Run the current Rust implementation and compare its deterministic outputs."""

import argparse
import csv
import os
import re
import subprocess
import sys
from decimal import Decimal
from pathlib import Path

from check import BATCHES, GATES, HERE, LOW, WHIR, gate_check, profile, read_records, require

DEFAULT = HERE.parent / "target" / "release" / ("column-bench.exe" if os.name == "nt" else "column-bench")


def run(exe, row, reps):
    name, seed, threads = row["name"], row["seed"], row["threads"]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("COL_", "CS_"))}
    env.update(COL_THREADS=threads, RAYON_NUM_THREADS=threads, COL_HASH="sha256",
               COL_DIGEST="1", COL_FULL_PROBE="0", COL_SPLIT="4",
               COL_PROFILE=profile(name), COL_HEAD_D="0")
    if name in LOW:
        env.update(CS_BASE="512", CS_DEG="6")
    args = [exe, "reuse", "4", "1", seed, str(reps), "r32p", "compact", "1", "20", "sc"]
    log = subprocess.check_output(args, env=env, text=True, encoding="utf8")

    def get(k):
        match = re.search(r"\b" + k + r"=(\S+)", log)
        require(match, f"column-bench did not report {k}")
        return match[1]

    expected = {
        "threads": threads, "seed": seed, "lg": "20", "wire": "4", "sc": "true",
        "tamper": "rejected", "result": "7340025", "b3": "false",
        "profile": profile(name), "params_bytes": row["parameter_bytes"],
        "all_bytes": row["wire_bytes"], "proof_hash": row["proof_hash"],
        "pow_trials": row["trials"], "verify_reps": str(reps),
    }
    if row["config_id"]:
        expected["config_id"] = row["config_id"]
    for key, value in expected.items():
        require(get(key) == value, (row["batch"], name, seed, key, value, get(key)))
    gates = re.findall(r"challenge=([0-9a-f]+) threshold=(\d+) nonce=(\d+)", log)
    challenges = [g[0] for g in gates]
    nonces = [int(g[2]) for g in gates]
    require(tuple(int(g[1]) for g in gates) == GATES[profile(name)], "gate schedules differ")
    require(challenges == row["challenges"].split(), "challenges differ")
    require(nonces == list(map(int, row["nonces"].split())), "nonces differ")
    gate_check(name, challenges, nonces, int(get("pow_trials")))
    total = Decimal(get("commit_ms")) + Decimal(get("open_ms"))
    work = Decimal(get("pow_ns")) / 1_000_000
    return (row["batch"], name, seed, threads, reps, get("setup_ms"), get("commit_ms"),
            get("open_ms"), total, work, total - work, get("avg_verify_ms"),
            get("all_bytes"), get("pow_trials"), get("config_id"), get("proof_hash"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe", type=Path, default=DEFAULT, help="path to column-bench")
    parser.add_argument("--batch", choices=BATCHES, default="tail")
    parser.add_argument("--count", type=int, default=1, help="number of consecutive seeds")
    parser.add_argument("--start", type=int, help="first recorded seed to replay")
    parser.add_argument("--reps", type=int, default=100, help="verifications per process")
    args = parser.parse_args()
    if not args.exe.is_file():
        parser.error("build column-bench first, or specify --exe")
    first, count, labels = BATCHES[args.batch]
    start = first if args.start is None else args.start
    if args.reps < 1 or args.count < 1 or start < first or start + args.count > first + count:
        parser.error(f"choose positive counts and seeds in {first}..{first + count - 1}")
    records = read_records()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("batch", "name", "seed", "threads", "verify_reps", "setup_ms",
                     "commit_ms", "open_ms", "total_ms", "pow_ms", "net_ms",
                     "verify_ms", "wire_bytes", "trials", "config_id", "proof_hash"))
    for seed in range(start, start + args.count):
        for name in labels:
            # The current implementation uses the delayed kernel for every profile.
            if name != "orig" and name not in WHIR:
                writer.writerow(run(args.exe.resolve(), records[args.batch, name, seed], args.reps))
                sys.stdout.flush()


if __name__ == "__main__":
    main()
