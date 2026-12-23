"""Linux single-worker verification and eight-worker proving experiment."""
import argparse
import csv
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parent
FIELDS = ("baby", "koala")
METHODS = ("eaa", "taylor", "v4", "hybrid", "J8", "C2")
WHIR = {"J8": ("low8", 3), "C2": ("caplow", 1)}
PROFILES = {"v4": "rational", "hybrid": "hybrid", "eaa": "eaa", "taylor": "taylor"}
CONFIGS = {"v4": (131072, 16384, 72, 37, 272, 80901),
           "eaa": (98304, 16384, 106, 34, 227, 94209),
           "taylor": (98304, 16384, 138, 34, 227, 111041)}


def require(test, message):
    if not test:
        raise ValueError(message)


def command(folder, method, field, seed):
    if method in WHIR:
        return [str(folder / "sha"), field, WHIR[method][0], str(seed), "random"]
    binary = "p1" if method in ("eaa", "taylor") else method
    return [str(folder / f"{binary}_{field}"), PROFILES[method], str(seed), "21", "random"]


def schedule(first, count):
    # Williams design. Each full six-seed block balances positions and all
    # ordered adjacent pairs in each field. The second field starts halfway round.
    for i in range(count):
        for field in FIELDS[::(-1 if i % 2 else 1)]:
            shift = i + (3 if field == "koala" else 0)
            yield field, first + i, [METHODS[(j + shift) % 6] for j in (0, 1, 5, 2, 4, 3)]


def topology():
    allowed = sorted(os.sched_getaffinity(0))
    require(len(allowed) >= 8, "need at least eight logical CPUs")
    return allowed


def processor():
    for line in Path("/proc/cpuinfo").read_text().splitlines():
        if line.startswith("model name"):
            return line.split(":", 1)[1].strip()
    return platform.machine()


def measure(args, log, cpu, slot):
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("CS_", "DUEL_", "COL_", "WHIR_", "ROW_TRACE", "P1_"))}
    env.update(CST_VERIFY_CPU=cpu, RAYON_NUM_THREADS="8", COL_HASH="sha256",
               DUEL_TARGET="130", DUEL_FOLD="53" if args[0].endswith("sha") else "4")
    with log.open("xb") as f:
        f.write(f"slot={slot} time_ns={time.time_ns()}\n".encode())
        f.flush()
        start = time.perf_counter_ns()
        child = sp.Popen(args, env=env, stdout=f, stderr=sp.STDOUT)
        pid, status, usage = os.wait4(child.pid, 0)
        require(pid == child.pid, "child PID mismatch")
        child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.perf_counter_ns() - start
        # Linux wait4 reports KiB for this child alone.
        peak = usage.ru_maxrss * 1024
        f.write(f"\nrun_exit={child.returncode} peak_bytes={peak} process_ns={elapsed}\n".encode())
    require(child.returncode == 0 and peak > 0, f"Failed child, see {log}")


def parse(log, field, seed, method, slot, cpu):
    data = dict(re.findall(r"\b(\w+)=([^\s]+)", log.read_text(encoding="utf-8")))

    def num(key):
        require(key in data, f"missing {key} in {log}")
        return int(data[key])

    def ms(*keys):
        return sum(num(k) for k in keys)/1e6 if all(k in data for k in keys) else ""

    require(num("slot") == slot and num("verify_workers") == 1, log)
    require(re.fullmatch(r"[0-9a-f]{64}", data["fixture_sha256"]), log)
    require(data["verify_cpu"] == cpu, log)
    if cpu != "auto":
        require(data["cpu_before"] == data["cpu_after"] == cpu, log)
    require(num("seed") == seed and num("verify_reps") == 21
            and data["tamper"] == "rejected" and num("run_exit") == 0, log)
    require(re.fullmatch(r"\d+,\d+,\d+", data["edge"]), log)
    if method in WHIR:
        profile, rate = WHIR[method]
        require(data["field"] == field and data["fixture"] == "random"
                and num("threads") == 8 and data["profile"] == profile
                and data["hash"] == "SHA256" and data["point"] == "base"
                and num("folding") == 53 and num("per_term") == 130
                and num("log_inverse_rate") == rate and num("budget") == 11
                and num("max_pow") <= 11 and float(data["upstream_algebraic_bits"]) >= 128, log)
        commit, opening, verify = map(num, ("commit_ns", "open_ns", "verify_ns"))
        require(commit + opening == num("total_ns")
                and num("total_bytes") == num("cm_bytes") + num("whir_bytes"), log)
    else:
        require(data["field"] == field.capitalize() + "Bear" and data["random"] == "true"
                and num("workers") == 8 and data["profile"].lower() == PROFILES[method], log)
        if "value" in data:
            require(data["value"].split(",") == [data["public_value"]] + ["0"]*5, log)
        require(re.fullmatch(r"[0-9a-f]{64}", data["proof_hash"]), log)
        if "max_bytes" in data:
            require(num("total_bytes") <= num("max_bytes"), log)
        if method in CONFIGS:
            spec = CONFIGS[method]
            require(num("total_bytes") <= spec[-1], log)
            for k, expected in zip(("n0", "n1", "s0", "s1", "terms", "max_bytes"), spec):
                if method in CONFIGS:
                    require(num(k) == expected, f"Unexpected {k} in {log}")
        if method in ("eaa", "taylor"):
            require(data["config"] == method and num("wire_bits") == 31, log)
            gates = re.findall(r"threshold=(\d+)", log.read_text(encoding="utf-8"))
            require([int(x) for x in gates] == [1<<53,1<<52], log)
        if method == "v4":
            require(data["config"] == "standard" and num("wire_bits") == 31
                    and data["unfused"] == data["copy_tail"] == "false", log)
        if "pow_gates" in data:
            require(num("pow_gates") == (3 if method=="hybrid" else 2), log)
        commit, opening, verify = map(num, ("bench_commit_ns", "prove_ns", "bench_verify_ns"))
    require(min(commit, opening, verify, num("total_bytes"), num("peak_bytes")) > 0, log)
    return dict(cpu=cpu, fixture_sha256=data["fixture_sha256"], time_ns=num("time_ns"), cpu_before=data["cpu_before"], cpu_after=data["cpu_after"],
                field=field, method=method, seed=seed, slot=slot, edge=data["edge"],
                public_value=num("public_value"), prove_ms=(commit+opening)/1e6,
                commit_ms=commit/1e6, open_ms=opening/1e6, verify_ms=verify/1e6, online_ms=(commit+opening+verify)/1e6,
                all_ms=(num("setup_ns")+commit+opening+verify)/1e6,
                proof_bytes=num("total_bytes"), setup_ms=num("setup_ns")/1e6,
                setup_prove_ms=(num("setup_ns")+commit+opening)/1e6,
                peak_MiB=round(num("peak_bytes")/2**20, 6), process_ms=num("process_ns")/1e6,
                verify_reps=21, tamper=data["tamper"], proof_hash=data.get("proof_hash", ""),
                head_ms=ms("head_ns", "head_tree_ns"), head_encode_ms=ms("head_ns"), head_tree_ms=ms("head_tree_ns"), tail_encode_ms=ms("tails_ns"),
                tail_tree_ms=ms("tail_trees_ns"), projection_ms=ms("projection_ns"),
                transpose_ms=ms("transpose_ns"), direction_ms=ms("direction_ns"),
                pow_ms=ms("pow_ns"), pow_trials=data.get("pow_trials", ""),
                public_bytes=data.get("public_bytes", ""), max_bytes=data.get("max_bytes", ""),
                pow_gates=data.get("pow_gates", ""), inclusive_bytes=data.get("inclusive_bytes",""),
                upstream_algebraic_bits=data.get("upstream_algebraic_bits", ""))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--samples", type=int, default=24, help="paired seeds per field, multiple of six")
    cli.add_argument("--first", type=int, default=72100)
    cli.add_argument("--bin", type=Path, default=ROOT / "bin")
    cli.add_argument("--out", type=Path, default=ROOT / "results")
    cli.add_argument("--cpu", type=int, help="logical CPU for the single verifier worker")
    cli.add_argument("--smoke", action="store_true", help="one seed per field, diagnostic only")
    args = cli.parse_args()
    if args.smoke:
        args.samples = 1
    require(sys.platform == "linux" and platform.machine() == "x86_64", "requires x86-64 Linux")
    require(args.samples > 0 and 0 <= args.first < args.first + args.samples <= 2**64, "seed range")
    require(args.smoke or args.samples % 6 == 0, "use a multiple of six seeds")
    cpus = topology()
    args.cpu = cpus[len(cpus)//2] if args.cpu is None else args.cpu
    require(args.cpu in cpus and args.cpu < 1024, "bad CPU")
    args.cpu = str(args.cpu)
    folder, out = args.bin.resolve(), args.out.resolve()
    files = {Path(command(folder, m, f, args.first)[0]) for m in METHODS for f in FIELDS}
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)}
    out.mkdir(parents=True, exist_ok=False)
    (out / "logs").mkdir()
    meta = dict(platform=platform.platform(), cpu=processor(), allowed_cpus=cpus,
                start_utc=datetime.now(timezone.utc).isoformat(), verify_cpu=args.cpu,
                smoke=args.smoke, python=sys.version, first=args.first, samples=args.samples,
                methods=METHODS, n=2**20, workers=8, hash="SHA256", verify_reps=21,
                fixture="random", whir_fold="53", whir_target=130, binaries_sha256=hashes)
    (out/"environment.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    with (out/"raw.csv").open("x", newline="", encoding="utf-8") as stream:
        writer = None
        for field, seed, order in schedule(args.first, args.samples):
            batch = []
            for slot, method in enumerate(order):
                log = out / "logs" / f"{field}-{seed}-{method}.log"
                measure(command(folder, method, field, seed), log, args.cpu, slot)
                batch.append(parse(log, field, seed, method, slot, args.cpu))
            require(len({(r["fixture_sha256"], r["public_value"], r["edge"]) for r in batch}) == 1,
                    f"fixture mismatch for {field} seed {seed}")
            if writer is None:
                writer = csv.DictWriter(stream, fieldnames=list(batch[0]))
                writer.writeheader()
            writer.writerows(batch)
            stream.flush()
            print(field, seed, *order, "OK", flush=True)
    from stats import analyze
    analyze(out)
    print((out/"summary.csv").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()

