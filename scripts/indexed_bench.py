"""Run Simple 4/2/2 with matched seeds and fresh processes. Python 3.10+.

python scripts/indexed_bench.py --out trial --bin-dir target/release --suite all
python scripts/indexed_bench.py --out trial --summarize

Core totals exclude setup and external evaluation. CLI wall times include startup,
I/O and shutdown. The OS file cache is not flushed. Medians are per column.
warm_ms uses the middle order statistic (upper middle for an even repeat count)
for both full and lean verifiers. cold_ms sums internal setup and first check.
"""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import tempfile
from time import perf_counter_ns


ROOT = Path(__file__).resolve().parents[1]
# (setup mode, Merkle implementation, codec, CLI profile)
CASES = {
    "legacy": ("legacy", "base", "full", None),
    "legacy_fast": ("legacy", "fast", "full", "low512"),
    "indexed": ("indexed", "fast", "full", "indexed"),
    "delta": ("indexed", "fast", "delta", "delta"),
    "delta56": ("indexed56", "fast", "delta", "delta56"),
    "delta78": ("indexed78", "fast", "delta", "delta78"),
}
EXPECTED = 7 * (2**20 - 1)
GATE = re.compile(
    r"pow_gate=(\d+) challenge=([0-9a-f]{64}) threshold=(\d+) "
    r"nonce=(\d+) trials=(\d+) ns=(\d+)"
)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(exe, args, env):
    start = perf_counter_ns()
    proc = subprocess.run([exe, *args], capture_output=True, env=env)
    wall = (perf_counter_ns() - start) / 1e6
    log = (proc.stdout + b"\n" + proc.stderr).decode("utf-8", "replace")
    if proc.returncode:
        raise RuntimeError(f"{exe.name} exit {proc.returncode}\n{log}")
    return log, wall


def environment(case, cli=False):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("COL_", "CS_"))}
    setup, merkle, codec, _ = CASES[case]
    env.update(COL_THREADS="8", COL_DIGEST="1", COL_FULL_PROBE="0", COL_HASH="sha256",
               COL_SPLIT="4", CS_MERKLE=merkle, RAYON_NUM_THREADS="8")
    if cli:
        env.update(COL_TIMING="1")
    else:
        env.update(COL_PROFILE="p79", COL_HEAD_D="0", CS_BASE="512", CS_DEG="6",
                   CS_SETUP=setup, CS_CODEC=codec)
    return env


def field(log, key):
    m = re.search(r"\b" + re.escape(key) + r"=(\S+)", log)
    require(m, f"missing {key}\n{log}")
    return m[1]


def receipts(r):
    challenges = r["challenges"].split()
    nonces = list(map(int, r["nonces"].split()))
    limits = list(map(int, r["thresholds"].split()))
    require(len(challenges) == len(nonces) == len(limits) == 4, "wrong gate count")
    require(limits == [
        30694920175042 if r["case"] == "delta78" else 80854648116131,
        247635824470756 if r["case"] == "delta56" else 61912810871891,
        252768709128434, 1142167875243927,
    ], "wrong gate schedule")
    for c, nonce, threshold in zip(challenges, nonces, limits):
        require(re.fullmatch("[0-9a-f]{64}", c) and 0 < threshold < 2**64, "gate format")
        inp = bytes.fromhex(c) + nonce.to_bytes(8, "little") + bytes(24)
        score = int.from_bytes(hashlib.sha256(inp).digest()[:8], "little")
        require(score < threshold, "failed work threshold")
    require(sum(nonces) + 4 == int(r["pow_trials"]), "inconsistent trial count")


def component_timers(log):
    def vector(key, count):
        result = re.search(r"\b" + key + r"=\[([^\]]+)\]", log)
        require(result, key)
        values = [float(x) for x in result[1].split(",")]
        require(len(values) == count, key)
        return values
    trees = vector("merkle_ms", 4)
    parts = vector("v_parts_ms", 5)
    return dict(tree_ms=round(sum(trees),6), tree_head_ms=trees[0],
                tree_tails_ms=round(sum(trees[1:]),6), auth_emit_ms=float(field(log,"auth_ms")),
                full_auth_check_ms=parts[1], encode_ms=round(sum(vector("encode_ms",4)),6))


def core(exe, case, seed, reps, logdir):
    args = ["reuse", "4", "1", str(seed), str(reps), "r32p", "compact", "1", "20", "sc"]
    log, _ = run(exe, args, environment(case))
    (logdir / f"{case}-{seed}.log").write_text(log, encoding="utf8")
    for key, wanted in {
        "verify_reps": reps, "seed": seed, "threads": 8, "b3": "false",
        "tamper": "rejected", "result": EXPECTED, "pow_gates": 4, "cm_bytes": 56,
        "setup_mode": CASES[case][0], "short_last": str(CASES[case][2] == "delta").lower(),
        "profile": "p79", "cs_base": 512, "cs_deg": 6, "fixed_bytes": 4072,
    }.items():
        require(field(log, key) == str(wanted), (case, seed, key, field(log, key)))
    draws = [78 if case == "delta78" else 79, 56 if case == "delta56" else 55, 28, 19]
    require(f" s={draws}" in log, (case, seed, "query schedule"))
    gates = GATE.findall(log)
    require([int(g[0]) for g in gates] == list(range(4)), "gate order")
    require(all(int(g[3]) + 1 == int(g[4]) for g in gates), "nonce mismatch")
    require(sum(int(g[5]) for g in gates) == int(field(log, "pow_ns")), "search timer")
    times = ("setup_ms commit_ms open_ms total_ms avg_verify_ms verify_ms first_verify_ms "
             "lean_setup_ms lean_first_ms lean_verify_ms public_eval_ms")
    row = {k: float(field(log, k)) for k in times.split()}
    for key in ("params_bytes", "lean_params_bytes", "pow_trials", "cm_bytes",
                "proof_bytes", "all_bytes", "auth_bytes", "fixed_bytes"):
        row[key] = int(field(log, key))
    require(abs(row["total_ms"] - row["commit_ms"] - row["open_ms"]) < 0.001, "total timer")
    row.update(verify_reps=reps, pow_ms=int(field(log, "pow_ns")) / 1e6,
               config_id=field(log, "config_id"), proof_hash=field(log, "proof_hash"),
               challenges=" ".join(g[1] for g in gates), thresholds=" ".join(g[2] for g in gates),
               nonces=" ".join(g[3] for g in gates), tamper=field(log, "tamper"))
    row.update(component_timers(log))
    receipts(dict(row, case=case))
    row["last_distinct"] = int(field(log, "last_distinct"))
    require(1 <= row["last_distinct"] <= 19, "final leaf count")
    row["net_ms"] = round(row["commit_ms"] + row["open_ms"] - row["pow_ms"], 6)
    row["setup_prove_ms"] = round(row["setup_ms"] + row["total_ms"], 6)
    row["full_cold_ms"] = round(row["setup_ms"] + row["first_verify_ms"], 6)
    row["lean_cold_ms"] = round(row["lean_setup_ms"] + row["lean_first_ms"], 6)
    lean = CASES[case][0] != "legacy"
    row["cold_ms"] = row["lean_cold_ms"] if lean else row["full_cold_ms"]
    row["warm_ms"] = row["lean_verify_ms"] if lean else row["verify_ms"]
    return row


def cli(exe, case, seed, work, tamper):
    env = environment(case, cli=True)
    flags = ["--profile", CASES[case][3], "--seed", str(seed)]
    table, point = work / "table", work / "point"
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        cm, y, proof = (Path(tmp) / name for name in ("cm", "y", "proof"))
        plog, pwall = run(exe, [*flags, "prove", table, cm, point, y, proof], env)
        verify = [*flags, "verify", cm, point, y, proof]
        vlog, vwall = run(exe, verify, env)
        require("ACCEPT" in vlog.split(), "missing CLI acceptance")
        require(y.read_bytes() == EXPECTED.to_bytes(24, "little"), "wrong MLE")
        a, b = cm.read_bytes(), proof.read_bytes()
        require(len(a) == 56 and len(b) == int(field(plog, "proof_bytes")), "wire length")
        if tamper:
            # Negative control in an independent, untimed process for each profile.
            proof.write_bytes(b[:-1] + bytes([b[-1] ^ 1]))
            bad = subprocess.run([exe, *verify], capture_output=True, env=env)
            require(bad.returncode == 1 and b"REJECT" in bad.stderr, "damaged proof accepted")
        setup = float(field(vlog, "setup_ms"))
        check = float(field(vlog, "verify_ms"))
        return dict(prove_wall_ms=pwall, prove_setup_ms=float(field(plog, "setup_ms")),
                    verify_wall_ms=vwall, verify_setup_ms=setup, verify_ms=check,
                    setup_first_ms=round(setup + check, 6),
                    verify_overhead_ms=round(vwall - setup - check, 6),
                    cm_bytes=len(a), proof_bytes=len(b), all_bytes=len(a) + len(b),
                    proof_hash=digest(a + b), cm_hash=digest(a),
                    tamper="rejected" if tamper else "")


def names(suite):
    return [k for k in CASES if suite == "core" or CASES[k][3]]


def measure(args, suite):
    binary = "column-bench" if suite == "core" else "column-switch"
    exe = args.bin_dir.resolve() / (binary + (".exe" if os.name == "nt" else ""))
    sha = digest(exe.read_bytes())
    logdir = args.out / "core_logs"
    labels = names(suite)
    with (args.out / f"{suite}.csv").open("x", newline="", encoding="utf8") as f, \
            tempfile.TemporaryDirectory(prefix="column-bench-") as tmp:
        work = Path(tmp)
        if suite == "core":
            logdir.mkdir()
        else:
            run(exe, ["sample", work / "table", work / "point"], environment("legacy_fast", True))
            require((work / "point").read_bytes() == (7).to_bytes(24, "little") * 20, "sample point")
            table = (work / "table").read_bytes()
            require(len(table) == 8 * 2**20, "sample table length")
            h = hashlib.sha256()
            for i in range(2**20):
                h.update(i.to_bytes(8, "little"))
            require(digest(table) == h.hexdigest(), "sample table content")
            del table
        writer = None
        for i in range(args.runs):
            seed = args.seed + i
            k = i % len(labels)
            for pos, case in enumerate(labels[k:] + labels[:k], 1):
                setup, merkle, codec, profile = CASES[case]
                print(suite, seed, case, flush=True)
                row = dict(case=case, seed=seed, position=pos, setup=setup, merkle=merkle,
                           codec=codec, profile=profile or "low512", binary_sha256=sha)
                if suite == "core":
                    row.update(core(exe, case, seed, args.reps, logdir))
                else:
                    row.update(cli(exe, case, seed, work, i == args.runs - 1))
                row["KiB"] = row["all_bytes"] / 1024
                if writer is None:
                    writer = csv.DictWriter(f, fieldnames=list(row), lineterminator="\n")
                    writer.writeheader()
                writer.writerow(row)
                f.flush()


def check(suite, path):
    with path.open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f))
    require(rows and len({r["binary_sha256"] for r in rows}) == 1, "missing or mixed binaries")
    data = {}
    for r in rows:
        case, seed = r["case"], int(r["seed"])
        key = case, seed
        require(key not in data and case in names(suite), key)
        data[key] = r
        require(re.fullmatch("[0-9a-f]{64}", r["proof_hash"]), key)
        require(int(r["cm_bytes"]) == 56 and int(r["proof_bytes"]) + 56 == int(r["all_bytes"]), key)
        require(float(r["KiB"]) * 1024 == int(r["all_bytes"]), key)
        if suite == "core":
            require(re.fullmatch("[0-9a-f]{64}", r["config_id"]), key)
            require(int(r["auth_bytes"]) + int(r["fixed_bytes"]) == int(r["all_bytes"]), key)
            require(r["tamper"] == "rejected", key)
            receipts(r)
            net = float(r["commit_ms"]) + float(r["open_ms"]) - float(r["pow_ms"])
            require(abs(net - float(r["net_ms"])) < 1e-5, key)
            if CASES[case][0] != "legacy":
                require(float(r["lean_verify_ms"]) > 0, key)
    seeds = sorted({s for _, s in data})
    for seed in seeds:
        for label in names(suite):
            require((label, seed) in data, (label, seed))
        full, delta = data["indexed", seed], data["delta", seed]
        saved = int(full["all_bytes"]) - int(delta["all_bytes"])
        require(24 <= saved <= 24 * 19 and saved % 24 == 0, ("delta bytes", seed))
        if suite == "core":
            for k in ("config_id", "challenges", "nonces", "pow_trials", "thresholds"):
                require(data["legacy", seed][k] == data["legacy_fast", seed][k], (seed, k))
                require(full[k] == delta[k], ("indexed vs delta", seed, k))
            for k in ("all_bytes", "proof_hash"):
                require(data["legacy", seed][k] == data["legacy_fast", seed][k], (seed, k))
            for row in (full, delta):
                require(24 * int(row["last_distinct"]) == saved, ("last distinct", seed))
        else:
            require(full["cm_hash"] == delta["cm_hash"], ("commitment", seed))
    if suite == "cli":
        for case in names(suite):
            require(data[case, seeds[-1]]["tamper"] == "rejected", case)
    return data


def summarize(out, suite, data):
    columns = [k for k in next(iter(data.values())) if k.endswith(("_ms", "_bytes"))
               or k in ("KiB", "pow_trials")]
    with (out / f"{suite}_medians.csv").open("w", newline="", encoding="utf8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["case", "n", "at_most_96", *columns])
        for case in names(suite):
            group = [r for (c, _), r in data.items() if c == case]
            med = {k: round(median(float(r[k]) for r in group), 9) for k in columns}
            writer.writerow([case, len(group), sum(float(r["KiB"]) <= 96 for r in group), *med.values()])
            keys = ("total_ms", "net_ms", "cold_ms", "warm_ms") if suite == "core" else (
                "prove_wall_ms", "verify_wall_ms", "verify_setup_ms", "verify_ms")
            print(case, " ".join(f"{k}={med[k]:.4f}" for k in (*keys, "KiB")))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True, help="output directory for logs and CSV")
    p.add_argument("--bin-dir", type=Path, default=ROOT / "target" / "release")
    p.add_argument("--runs", type=int, default=20)
    p.add_argument("--reps", type=int, default=20, help="core verifier repetitions per process")
    p.add_argument("--seed", type=int, default=2600)
    p.add_argument("--suite", choices=("core", "cli", "all"), default="all")
    p.add_argument("--summarize", action="store_true", help="check existing CSV and regenerate medians only")
    args = p.parse_args()
    if min(args.reps, args.runs) < 1 or not (0 <= args.seed < args.seed + args.runs <= 2**64):
        p.error("positive counts and u64 seeds required")
    suites = ["core", "cli"] if args.suite == "all" else [args.suite]
    args.out.mkdir(parents=True, exist_ok=True)
    if not args.summarize:
        for suite in suites:
            if (args.out / f"{suite}.csv").exists():
                p.error("recording already exists, choose another directory or use --summarize")
    records = {}
    for suite in suites:
        if not args.summarize:
            measure(args, suite)
        records[suite] = check(suite, args.out / f"{suite}.csv")
        summarize(args.out, suite, records[suite])
    if args.suite == "all":
        for key, cli_row in records["cli"].items():
            for k in ("proof_hash", "all_bytes"):
                require(records["core"][key][k] == cli_row[k], ("CLI/core mismatch", key, k))
        print("All CLI proof digests and lengths match the core benchmark.")


if __name__ == "__main__":
    main()
