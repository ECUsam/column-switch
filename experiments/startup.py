"""Compare fresh CLI processes. Does not attempt to evict OS file caches."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

DIGEST = "3610fe732cfedaf62735fca3538e8ecbab72653dfb4fe0bd5afde11aa1c30cea"
ENV = dict(os.environ, COL_HASH="sha256", COL_TIMING="1", COL_THREADS="8", COL_SPLIT="4")
GROUP = ["cm", "z", "y", "proof"]


def run(exe, wd, args):
    start = perf_counter_ns()
    p = subprocess.run([exe, *args], cwd=wd, env=ENV, capture_output=True, text=True, check=True)
    wall = (perf_counter_ns() - start) / 1e6
    timings = dict(re.findall(r"(\w+_ms)=([\d.]+)", p.stderr))
    if args[0].startswith("verify") and p.stdout.strip() != "ACCEPT":
        raise ValueError(p.stdout)
    return wall, timings.get("setup_ms", ""), timings.get("verify_ms", "")


def measure(args):
    variants = {"seed": args.live.resolve(), "fixed": args.fixed.resolve()}
    if args.legacy:
        variants["legacy"] = args.legacy.resolve()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["iteration", "mode", "statements", "exe_bytes", "wall_ms", "setup_ms", "first_ms"])
    with TemporaryDirectory() as tmp:
        wd = Path(tmp)
        run(variants["seed"], wd, ["sample", "table", "z"])
        for name in ["seed", "fixed"]:
            files = ["cm"+name, "z", "y"+name, "proof"+name]
            run(variants[name], wd, ["prove", "table", *files])
            for x, y in zip(files, GROUP):
                if x == y:
                    continue
                if name == "seed":
                    (wd/x).rename(wd/y)
                elif (wd/x).read_bytes() != (wd/y).read_bytes():
                    raise ValueError(f"{y} differs")
        if hashlib.sha256((wd/"cm").read_bytes()+(wd/"proof").read_bytes()).hexdigest() != DIGEST:
            raise ValueError("failed the seed 2600 known-answer test")
        (wd/"table").unlink()
        for i in range(args.rounds):
            names = list(variants)
            names = names[i % len(names):] + names[:i % len(names)]
            if i // len(names) % 2:
                names.reverse()
            for n in ((1, 16) if i % 2 == 0 else (16, 1)):
                for name in names:
                    if n > 1 and name == "legacy":
                        continue
                    exe = variants[name]
                    times = run(exe, wd, ["verify" if n == 1 else "verify-many"] + GROUP * n)
                    writer.writerow([i, name, n, exe.stat().st_size, *times])
                    sys.stdout.flush()


def summarize(path):
    with path.open(encoding="utf-8-sig") as f:
        rows = list(csv.DictReader(f))
    for n, mode in sorted({(int(r["statements"]), r["mode"]) for r in rows}):
        batch = [r for r in rows if r["mode"] == mode and int(r["statements"]) == n]
        def med(k):
            return median(float(r[k]) for r in batch) if batch[0][k] else float("nan")
        print(f"{mode} n={n} processes={len(batch)} setup={med('setup_ms'):.5f} "
              f"first={med('first_ms'):.4f} wall={med('wall_ms'):.3f} each={med('wall_ms')/n:.3f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("fixed", "live", "legacy", "summary"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--rounds", type=int, default=24)
    args = parser.parse_args()
    if args.summary:
        summarize(args.summary)
    elif args.fixed and args.live and args.rounds > 0:
        measure(args)
    else:
        parser.error("specify --fixed and --live with a positive number of rounds")
