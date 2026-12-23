"""Replay all tabulations from the raw logs without needing the binaries."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from bench import FIELDS, METHODS, ROOT, require
from stats import analyze, validate, write


def read_csv(file):
    with file.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def check_rows(d, scratch, rows):
    analyze(scratch, rows)
    write(scratch/"raw.csv", rows)
    for name in ("raw.csv", "summary.csv", "pairs.csv"):
        require(read_csv(d/name) == read_csv(scratch/name), f"table mismatch {d/name}")


def check(result):
    require((result/"source.sha256").read_bytes() == (ROOT/"SHA256SUMS").read_bytes(),
            "different source snapshot")
    binaries = {Path(n).name: h for h,n in (line.split() for line in
                (result/"binaries.sha256").read_text().splitlines())}
    require(set(binaries) == {"sha", "v4_baby", "v4_koala", "p1_baby", "p1_koala",
                              "hybrid_baby", "hybrid_koala"}, "driver set")
    require(all(re.fullmatch(r"[a-f0-9]{64}", h) for h in binaries.values()), "binary digests")
    tests = 0
    for crate in ("p1", "base"):
        for field in FIELDS:
            s = (result/"logs"/f"test-{crate}-{field}.log").read_text(encoding="utf-8")
            n = sum(map(int, re.findall(r"test result: ok\. (\d+) passed", s)))
            require(n > 0 and "FAILED" not in s and " 0 failed;" in s, f"tests {crate} {field}")
            tests += n
    print(f"PASS four Rust test suites, {tests} passed across builds")
    combined, blocks, setup = [], [], None
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        for index,(d, first, count) in enumerate((("smoke",71100,1), ("first",72100,24),
                                                 ("second",72124,24))):
            folder = result/d
            env = json.loads((folder/"environment.json").read_text())
            require(env["binaries_sha256"] == binaries, f"driver identity {d}")
            require(env["first"] == first and env["samples"] == count and
                    env["smoke"] == (index == 0), f"schedule {d}")
            cfg = {k:v for k,v in env.items() if k not in ("first","samples","smoke","start_utc")}
            require(setup is None or setup == cfg, f"machine/parameters changed {d}")
            setup = cfg
            require(int(cfg["verify_cpu"]) in cfg["allowed_cpus"] and len(cfg["allowed_cpus"]) >= 8,
                    "unavailable CPU")
            require(cfg["fixture"] == "random" and cfg["whir_fold"] == "53" and
                    cfg["whir_target"] == 130 and cfg["hash"] == "SHA256", "method parameters")
            rows = validate(folder)
            check_rows(folder, scratch, rows)
            if index == 0:
                continue
            combined.extend(rows)
            for row in read_csv(folder/"pairs.csv"):
                if row["metric"] in ("prove_ms","online_ms","setup_prove_ms","verify_ms","proof_bytes"):
                    blocks.append(dict(run=str(index), **row))
        require(len(combined) == 576, "incomplete run")
        check_rows(result/"pooled", scratch, combined)
        require(read_csv(result/"pooled"/"runs.csv") == blocks, "run-level pairs")
    print("PASS 12 unpooled warm-ups, 576 independent measurements and all statistics")
    require(all(a["time_ns"] < b["time_ns"] for a,b in zip(combined,combined[1:])), "run order")
    require(len({r["fixture_sha256"] for r in combined}) == 96, "unique workloads")
    for f in FIELDS:
        for m in METHODS:
            slots = [r["slot"] for r in combined if (r["field"],r["method"]) == (f,m)]
            require(sorted(slots) == sorted(list(range(6))*8), f"position counts {f} {m}")
    print("PASS 96 full input + point SHA-256 digests matched across six methods")
    print("PASS both fields, eight appearances per slot and method")
    refs = read_csv(ROOT/"reference.csv")
    matched = {(r["field"],str(r["seed"]),r["method"]):r for r in combined}
    require(len(matched) == 576 and len(refs) == 384, "reference count")
    covered = set()
    for ref in refs:
        key = (ref["field"],ref["seed"],ref["method"])
        require(key not in covered, f"duplicate {key}")
        covered.add(key)
        require(all(str(matched[key][k]) == v for k,v in ref.items()), f"wire mismatch {key}")
    print("PASS 384 deterministic commitment + opening hashes, lengths and values vs original fixtures")
    print("field method  prove_ms  verify_ms  p95_verify_ms  proof_KiB  peak_MiB")
    for row in read_csv(result/"pooled"/"summary.csv"):
        print(row["field"], row["method"], *(f"{float(row[k]):.4f}" for k in
              ("prove_ms","verify_ms","p95_verify_ms","proof_KiB","peak_MiB")))
    for name in ("raw.csv","pairs.csv","summary.csv"):
        print(name, hashlib.sha256((result/"pooled"/name).read_bytes()).hexdigest())


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("result", nargs="?", type=Path, default=ROOT/"results")
    check(ap.parse_args().result)
