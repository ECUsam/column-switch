"""Recompute Table 4 and its four Figure 6(a) points from the Tokyo logs."""

import csv
import hashlib
import io
import re
from decimal import Decimal
from pathlib import Path
from statistics import median
from zipfile import ZipFile


DATA = Path(__file__).resolve().parent
TOKYO_SHA256 = "e9973d6dfedd2810345df057cd44dd3fc882e8411aa395ad137706dbb1cec174"
SEEDS = range(51400, 51428)
FIELDS = {"baby": "BabyBear", "koala": "KoalaBear"}
PROFILES = {"hybrid": "Hybrid", "J8": "WHIR-J8"}
METRICS = ("commit_ms", "open_ms", "prove_ms", "verify_ms", "proof_KiB", "peak_MiB")

# Table 4, in METRICS order. Ratios are computed on unrounded, seed-matched runs.
PAPER = {
    ("baby", "hybrid"): "5.51 8.72 14.26 0.675 96.60 49.9",
    ("baby", "J8"): "8.76 76.31 85.02 0.461 95.80 250.5",
    ("koala", "hybrid"): "5.52 8.62 14.15 0.659 96.46 49.9",
    ("koala", "J8"): "8.73 76.70 85.38 0.450 96.08 250.5",
}
RATIOS = {"baby": "5.96 [5.91, 6.04]", "koala": "6.04 [5.94, 6.07]"}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read_run(archive, row):
    field, name, seed = (row[k] for k in ("field", "name", "seed"))
    path = f"Tokyo/rs_mother/trial/logs/{field}-{seed}-{name}.txt"
    raw = archive.read(path)
    check(hashlib.sha256(raw).hexdigest() == row["sha256_log"], path)
    log = dict(re.findall(r"\b(\w+)=(\S+)", raw.decode("utf-8")))
    hybrid = name == "hybrid"
    expected = {"seed": seed, "slot": row["slot"], "run_exit": "0",
                "verify_reps": "21", "tamper": "rejected"}
    if hybrid:
        expected.update(field=FIELDS[field], profile="Hybrid", workers="8")
        commit, opening, verify = "bench_commit_ns", "prove_ns", "bench_verify_ns"
    else:
        expected.update(field=field, profile="low8", threads="8", hash="SHA256")
        commit, opening, verify = "commit_ns", "open_ns", "verify_ns"
    for key, value in expected.items():
        check(log[key] == value, f"{path} {key}")
    check(row["hash_backend"] == "SHA-256", path)
    c, o, v = (Decimal(log[k]) / 1_000_000 for k in (commit, opening, verify))
    values = (c, o, c + o, v, Decimal(log["total_bytes"]) / 1024,
              Decimal(log["peak_bytes"]) / 2**20)
    run = dict(zip(METRICS, values, strict=True))
    for key, value in run.items():
        check(value == Decimal(row[key]) and value > 0, f"{path} {key}")
    return run, (log["public_value"], log["edge"])


def main():
    blob = (DATA / "Tokyo.zip").read_bytes()
    check(hashlib.sha256(blob).hexdigest() == TOKYO_SHA256, "Unexpected digest for the archived Linux runs")
    runs, fixtures = {}, {}
    with ZipFile(io.BytesIO(blob)) as archive:
        text = archive.read("Tokyo/tables/raw_8t.csv").decode("utf-8")
        for row in csv.DictReader(io.StringIO(text)):
            if row["panel"] != "main" or row["name"] not in PROFILES:
                continue
            key = row["field"], row["name"], int(row["seed"])
            check(key not in runs, f"Duplicate run {key}")
            runs[key], fixtures[key] = read_run(archive, row)
    check(set(runs) == {(f, p, s) for f in FIELDS for p in PROFILES for s in SEEDS},
          "Expected 28 seeds for each of the four cells")
    with (DATA / "linux_frontier.csv").open(encoding="utf-8", newline="") as f:
        points = [r for r in csv.DictReader(f) if r["trial"] == "main"]

    print("Field      Scheme   " + " ".join(METRICS))
    for field, title in FIELDS.items():
        for name, label in PROFILES.items():
            cell = [runs[field, name, seed] for seed in SEEDS]
            med = {k: median(r[k] for r in cell) for k in METRICS}
            [point] = [p for p in points if p["field"] == title and p["key"] == name]
            check(int(point["runs"]) == len(cell)
                  and Decimal(point["median_KiB"]) == med["proof_KiB"]
                  and Decimal(point["median_prove_ms"]) == med["prove_ms"],
                  f"Figure 6(a) mismatch for {title} {label}")
            line = " ".join(f"{med[k]:.{digits}f}"
                            for k, digits in zip(METRICS, (2, 2, 2, 3, 2, 1), strict=True))
            check(line == PAPER[field, name], f"Table 4 mismatch for {title} {label}")
            print(f"{title:<10} {label:<8} {line}")
        ratios = []
        for seed in SEEDS:
            h, j = (field, "hybrid", seed), (field, "J8", seed)
            check(fixtures[h] == fixtures[j], f"Fixture mismatch for {title} {seed}")
            ratios.append(runs[j]["prove_ms"] / runs[h]["prove_ms"])
        ratios.sort()
        result = f"{median(ratios):.2f} [{ratios[8]:.2f}, {ratios[19]:.2f}]"
        check(result == RATIOS[field], f"Paired ratio mismatch for {title}")
        print(f"{title} paired WHIR-J8 / Hybrid proving time   {result}")
    print(f"PASS   {len(runs)} logs, Table 4 and four Figure 6(a) points")


if __name__ == "__main__":
    main()
