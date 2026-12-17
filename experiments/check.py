"""Check recorded SHA-256 gate receipts and recompute paired statistics."""

import csv
import hashlib
import re
from decimal import Decimal
from fractions import Fraction
from functools import cache
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
BATCHES = {
    "legacy": (2410, 6, ("base",)),
    "release": (2410, 6, ("base", "p79", "p78")),
    "check96": (2500, 20, ("p79", "low512", "jb32", "jbsize", "jb96")),
    "tail": (2600, 24, ("orig", "delayed", "jb96")),
}
LOW = ("low512", "orig", "delayed")
WHIR = {
    # (tree height, draws, bytes per leaf), in commitment order
    "jb32": ((18, 78, 256), (14, 78, 384), (12, 46, 384), (14, 33, 24)),
    "jbsize": ((19, 58, 256), (17, 38, 384), (15, 29, 384), (17, 23, 24)),
    "jb96": ((19, 58, 256), (17, 38, 384), (16, 26, 384), (18, 21, 24)),
}
GATES = {
    "base": (44541799380097, 35386813354191, 144499556866534, 652776016549347),
    "p79": (80854648116131, 61912810871891, 252768709128434, 1142167875243927),
    "p78": (30694920175042, 61912810871891, 252768709128434, 1142167875243927),
    "jb32": (100183095614179, 100183095614179, 119341646686270, 318249633159773),
    "jbsize": (132907788843682, 88160982783691, 547066480562937, 366560702867231),
    "jb96": (132907788843682, 88160982783691, 1266595669123346, 571530616964201),
}


def profile(name):
    return "p79" if name in LOW else name


def require(ok, label):
    if not ok:
        raise ValueError(label)


def gate_check(name, challenges, nonces, trials):
    limits = GATES[profile(name)]
    require(len(challenges) == len(nonces) == 4, "wrong gate count")
    for ch, n, threshold in zip(challenges, nonces, limits):
        require(re.fullmatch("[a-f0-9]{64}", ch), "bad challenge")
        msg = bytes.fromhex(ch) + n.to_bytes(8, "little") + bytes(24)
        score = int.from_bytes(hashlib.sha256(msg).digest()[:8], "little")
        require(score < threshold, "invalid work receipt")
    require(sum(nonces) + 4 == trials, "inconsistent trial count")


@cache
def expected_kib(p):
    """Exact expectation under independent uniform draws with replacement."""
    if p in WHIR:
        fixed = 4264
        tables = WHIR[p]
    else:
        fixed = 4072
        head = {"base": 82, "p79": 79, "p78": 78}[p]
        tables = ((18, head, 256), (15, 55, 192), (14, 28, 192), (13, 19, 192))
    cost = Fraction(fixed)
    for height, draws, width in tables:
        above = Fraction(1)
        for j in range(1, height + 1):
            n = 1 << j
            here = n * (1 - Fraction(n - 1, n) ** draws)
            cost += 32 * (2 * above - here)
            above = here
        cost += width * (draws if p in WHIR else above)
    return cost / 1024


def read_records():
    records = {}
    with (HERE / "observations.csv").open(encoding="utf8", newline="") as f:
        for row in csv.DictReader(f):
            batch, name, seed = row["batch"], row["name"], int(row["seed"])
            key = batch, name, seed
            require(key not in records, ("duplicate record", key))
            start, count, labels = BATCHES[batch]
            require(name in labels and start <= seed < start + count, key)
            require(int(row["threads"]) == (1 if batch == "legacy" else 8), key)
            require(int(row["verify_reps"]) == 100, key)
            gate_check(name, row["challenges"].split(), list(map(int, row["nonces"].split())),
                       int(row["trials"]))
            if name in WHIR:
                require(not row["config_id"] and not row["proof_hash"], key)
                fixed = 4264
            else:
                require(re.fullmatch("[a-f0-9]{64}", row["proof_hash"]), key)
                if batch != "legacy":
                    require(re.fullmatch("[a-f0-9]{64}", row["config_id"]), key)
                require(int(row["parameter_bytes"]) == (25422592 if name in LOW else 25168640), key)
                fixed = 4072
            require(int(row["wire_bytes"]) == fixed + int(row["auth_or_hint_bytes"]), key)
            for field, value in row.items():
                if field.endswith("_ms") and value:
                    require(Decimal(value) >= 0, (key, field))
            row["total_ms"] = Decimal(row["commit_ms"]) + Decimal(row["open_ms"])
            row["net_ms"] = row["total_ms"] - Decimal(row["pow_ms"])
            require(row["net_ms"] > 0, key)
            row["KiB"] = Decimal(row["wire_bytes"]) / 1024
            row["peak_MiB"] = Decimal(row["peak_bytes"]) / 2**20
            records[key] = row
    expected = sum(count * len(labels) for _, count, labels in BATCHES.values())
    require(len(records) == expected, "missing observations")
    for left, right in [(("legacy", "base"), ("release", "base")),
                        (("tail", "orig"), ("tail", "delayed"))]:
        start, count, _ = BATCHES[left[0]]
        for seed in range(start, start + count):
            x, y = records[(*left, seed)], records[(*right, seed)]
            for k in ("proof_hash", "trials", "nonces", "challenges", "wire_bytes", "config_id"):
                if k != "config_id" or left[0] != "legacy":
                    require(x[k] == y[k], (left, right, seed, k))
    return records


def main():
    records = read_records()
    with (HERE / "replay.csv").open(encoding="utf8", newline="") as f:
        replay = list(csv.DictReader(f))
    require([int(row["seed"]) for row in replay] == list(range(2600, 2624)), "replay seeds")
    for row in replay:
        source = records["tail", "delayed", int(row["seed"])]
        for key in ("config_id", "wire_bytes", "proof_hash", "trials"):
            require(str(source[key]) == row[key], ("replay", row["seed"], key))
        require(Decimal(row["total_ms"]) == Decimal(row["commit_ms"]) + Decimal(row["open_ms"]), "total")
        require(Decimal(row["net_ms"]) == Decimal(row["total_ms"]) - Decimal(row["pow_ms"]), "net")
    print("Delayed replay medians", {k: str(median(Decimal(r[k]) for r in replay))
                                     for k in ("total_ms", "net_ms", "verify_ms", "wire_bytes")})
    print(f"Checked {len(records)} records and {4*len(records)} final gate nonces.")
    for p, limits in GATES.items():
        trials = sum(Fraction(2**64, t) for t in limits)
        print(f"{p:6} expected KiB={float(expected_kib(p)):.9f} trials={float(trials):.6f}")
    cols = ("commit_ms", "open_ms", "total_ms", "pow_ms", "net_ms", "verify_ms",
            "KiB", "peak_MiB", "trials", "setup_ms", "head_ms", "tail_encode_ms",
            "tail_mix_pack_ms", "verify_tree_ms", "terminal_ms")
    print("\nBatch,profile,n,at_most_96," + ",".join(cols))
    for batch, (start, n, labels) in BATCHES.items():
        groups = {p: [records[batch, p, i] for i in range(start, start + n)] for p in labels}
        for p, rows in groups.items():
            values = [str(median(Decimal(r[k]) for r in rows)) if rows[0][k] != "" else ""
                      for k in cols]
            print(batch, p, n, sum(r["KiB"] <= 96 for r in rows), *values, sep=",")
        for baseline in (label for label in labels if label in WHIR):
            for p in labels:
                if p in WHIR:
                    continue
                for k in ("net_ms", "total_ms", "verify_ms"):
                    ratios = [Decimal(y[k]) / Decimal(x[k])
                              for x, y in zip(groups[p], groups[baseline])]
                    print(f"  {baseline}/{p} {k}: median={median(ratios):.6f} "
                          f"above 1={sum(r > 1 for r in ratios)}/{n}")
        if batch == "tail":
            for k in ("tail_mix_pack_ms", "tail_encode_ms", "net_ms", "total_ms", "verify_ms"):
                diff = [Decimal(x[k]) - Decimal(y[k])
                        for x, y in zip(groups["orig"], groups["delayed"])]
                print(f"  orig minus delayed {k}: median={median(diff)} "
                      f"positive={sum(d > 0 for d in diff)}/{n}")


if __name__ == "__main__":
    main()
