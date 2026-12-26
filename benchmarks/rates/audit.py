"""Replay Rev. 11.2 or validate a fresh WHIR comparison. Python 3.10+, stdlib."""
import argparse
import csv
import hashlib
import io
import json
import re
from collections import Counter
from itertools import permutations
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent
FIELDS = ("baby", "koala")
WHIR = [f"{profile}-{fold}-{scheme}" for profile in ("J2", "J4", "J8", "C2")
        for fold in ("53", "4") for scheme in ("auto", "flat")]
METHODS = ["v4", "taylor", *WHIR]
BLOCK = len(METHODS)
FULL = {"fixture_sha256", "public_value", "edge", "proof_hash"}
NUMERIC = set("""field seed method proof_bytes setup_ns commit_ns open_ns first_ns
    all21_ns cpu_before cpu_after workers verify_workers verify_reps tamper
    queries rates upstream_bits max_pow slot""".split())


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read_csv(path, columns=None):
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream)
        if columns is not None:
            names = reader.fieldnames or []
            require(set(names) == columns and len(names) == len(columns), f"{path.name} schema")
        rows = list(reader)
    require(all(None not in row and None not in row.values() for row in rows), f"{path.name} width")
    return rows


def environment(folder, archived):
    env = json.loads((folder / "environment.json").read_text(encoding="utf-8"))
    require(env["order"] == METHODS and env["samples"] in (18, 36)
            and env["first"] == 72100 and env["excluded_warmup_seed"] == 71100
            and env["n"] == 2**20 and env["reps"] == 21, "experiment parameters")
    cpus = env["cpus"]
    require(env["prover_workers"] == len(cpus) == len(set(cpus)) == 8
            and env["verifier_cpu"] in cpus, "affinity mask")
    patch = hashlib.sha256((ROOT / "timers.patch").read_bytes()).hexdigest()
    require(patch == env["patch_sha256"], "timers.patch checksum")
    if archived:
        require(env["samples"] == 36 and cpus == [0, 1, 10, 11, 12, 13, 14, 15]
                and env["verifier_cpu"] == 12 and "125H" in env["model"]
                and env["os"].startswith("Windows-11") and "rustc 1.99.0" in env["rust"],
                "archived environment")
    return env


def profile(row, profiles, where):
    name = row["method"]
    tag, fold, mode = name.split("-")
    log_rate = {"2": 1, "4": 2, "8": 3}[tag[-1]]
    expected = []
    for length in ([5, 3, 3] if fold == "53" else [4, 4, 4]):
        if mode == "auto":
            log_rate += length - 1
        expected.append(log_rate)
    require(list(map(int, row["rates"].split())) == expected, f"{where} rates")
    queries = list(map(int, row["queries"].split()))
    require(len(queries) == 4 and min(queries) > 0 and (mode == "auto" or len(set(queries)) == 1),
            f"{where} queries")
    require(0 <= int(row["max_pow"]) <= 11 and 128 <= float(row["upstream_bits"]) < 256,
            f"{where} WHIR estimates")
    sig = tuple(row[key] for key in ("rates", "queries", "upstream_bits", "max_pow"))
    require(profiles.setdefault((row["field"], name), sig) == sig, f"{where} changing profile")


def metrics(row, where):
    c, o, f, total, s = [int(row[key]) / 1e6 for key in
                         ("commit_ns", "open_ns", "first_ns", "all21_ns", "setup_ns")]
    size = int(row["proof_bytes"]) / 1024
    require(min(c, o, f, total - f, s, size) > 0, f"{where} invalid measurement")
    return dict(C=c, O=o, P=c+o, F=f, R=(total-f)/20, V=total/21, PF=c+o+f, S=s, KiB=size)


def check_panel(folder, env, archived, reference, profiles, warmup):
    filename = "warmup.csv" if warmup else "raw.csv"
    start, count = (71100, 1) if warmup else (72100, env["samples"])
    rows = read_csv(folder / filename, NUMERIC if archived else NUMERIC | FULL)
    require(len(rows) == count * len(FIELDS) * BLOCK, f"{filename} row count")
    stream = iter(rows)
    cpu = str(env["verifier_cpu"])
    data = {field: [] for field in FIELDS}
    # Williams design. The second field is shifted by half a block.
    offsets = [0, 1, 17, 2, 16, 3, 15, 4, 14, 5, 13, 6, 12, 7, 11, 8, 10, 9]
    for i in range(count):
        for field in (FIELDS if i % 2 == 0 else FIELDS[::-1]):
            seed = str(start + i)
            group = {}
            fixtures = set()
            for slot, offset in enumerate(offsets):
                row = next(stream)
                name = METHODS[(offset + i + 9 * (field == "koala")) % BLOCK]
                where = f"{filename} {field} {seed} {name}"
                require((row["field"], row["seed"], row["slot"], row["method"])
                        == (field, seed, str(slot), name), f"{where} scheduling")
                require(row["tamper"] == "rejected" and row["workers"] == "8"
                        and row["verify_workers"] == "1" and row["verify_reps"] == "21"
                        and row["cpu_before"] == row["cpu_after"] == cpu, f"{where} controls")
                if not archived:
                    require(re.fullmatch("[0-9a-f]{64}", row["fixture_sha256"])
                            and re.fullmatch("[0-9]+", row["public_value"])
                            and re.fullmatch("[0-9]+,[0-9]+,[0-9]+", row["edge"]), f"{where} fixture")
                    fixtures.add((row["fixture_sha256"], row["public_value"], row["edge"]))
                if name in WHIR:
                    profile(row, profiles, where)
                else:
                    if name == "v4":
                        require(int(row["proof_bytes"]) <= 80901, f"{where} size cap")
                    if not warmup:
                        ref = reference[field, seed, name]
                        keys = ["proof_bytes"] if archived else list(ref)
                        require(all(row[k] == ref[k] for k in keys), f"{where} reference mismatch")
                group[name] = metrics(row, where)
            if not archived:
                require(len(fixtures) == 1, f"{field} {seed} unmatched statements")
            data[field].append(group)
    if not warmup:
        for field, groups in data.items():
            for base in range(0, count, BLOCK):
                orders = [list(g) for g in groups[base:base+BLOCK]]
                adjacent = Counter(pair for order in orders for pair in zip(order, order[1:]))
                require(all(len(set(slot)) == BLOCK for slot in zip(*orders))
                        and adjacent == Counter(permutations(METHODS, 2)), f"{field} block balance")
    print(f"PASS {filename} ({len(rows)} rows)")
    return data


def paired(groups, name, key):
    ratios = sorted(g[name][key] / g["v4"][key] for g in groups)
    # Nearest-rank quartiles. A tie contributes to neither win count.
    n = len(groups)
    return dict(median_ratio=round(median(ratios), 5), v4_wins=sum(r > 1 for r in ratios),
                q1=round(ratios[(n-1)//4], 5), q3=round(ratios[(3*n-1)//4], 5))


def summarize(data, profiles):
    summary, pairs = [], []
    for field, groups in data.items():
        for name in METHODS:
            values = {key: round(median(g[name][key] for g in groups), 7) for key in groups[0][name]}
            summary.append(dict(field=field, method=name, **values))
            for key in ("P", "F", "R", "PF", "KiB", "C", "O"):
                pairs.append(dict(field=field, method=name, metric=key, **paired(groups, name, key)))
    settings = [dict(field=f, method=m, rates=r, queries=q, bits=b, max_pow=p)
                for (f, m), (r, q, b, p) in sorted(profiles.items())]
    return {"summary.csv": summary, "pairs.csv": pairs, "profiles.csv": settings}


def tables(reports, archived, out):
    for name, rows in reports.items():
        stream = io.StringIO()
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
        text = stream.getvalue()
        if archived:
            require((ROOT / "summary" / name).read_text(encoding="utf-8") == text, f"{name} differs")
        if out is not None:
            require(out.resolve() != (ROOT / "summary").resolve(), "choose a separate output folder")
            out.mkdir(parents=True, exist_ok=True)
            (out / name).write_text(text, encoding="utf-8", newline="\n")
    if archived:
        print("PASS summary.csv, pairs.csv, profiles.csv")


def report(data, archived):
    for field, groups in data.items():
        print(f"{field} median paired WHIR/v4 ratios")
        for name in ("J8-53-auto", "J8-53-flat", "J2-53-flat", "C2-53-flat"):
            p = paired(groups, name, "P")["median_ratio"]
            size = paired(groups, name, "KiB")["median_ratio"]
            wins = sum(g[name]["P"] < g["v4"]["P"] for g in groups)
            print(f"  {name} P {p:.5f}, bytes {size:.5f}, WHIR proves faster {wins}/{len(groups)}")
            if archived and name == "C2-53-flat":
                require(wins == (33 if field == "baby" else 31), f"{field} C2 wins")
        for family in ("J", "C"):
            settings = [m for m in WHIR if m.startswith(family)]
            panels = [groups] + [groups[i:i+BLOCK] for i in range(0, len(groups), BLOCK)]
            winners = [min(settings, key=lambda m: median(g[m]["P"] for g in panel))
                       for panel in panels]
            print(f"  {family} lowest median P (overall, then blocks) " + ", ".join(winners))
            if archived:
                require(set(winners) == {family + "2-53-flat"}, f"{field} {family} ranking")

    all_groups = data["baby"] + data["koala"]
    n = len(all_groups)
    fixed = [(g[m], g[m.replace("-flat", "-auto")]) for g in all_groups
             for m in WHIR if m.endswith("-flat")]
    tradeoff = sum(f["P"] < a["P"] and f["KiB"] > a["KiB"] for f, a in fixed)
    first, size = [sum(g["v4"][k] < min(g[m][k] for m in WHIR) for g in all_groups)
                   for k in ("F", "KiB")]
    taylor = sum(g["v4"]["PF"] < g["taylor"]["PF"] for g in all_groups)
    print(f"Fixed rates faster and larger than automatic rates {tradeoff}/{len(fixed)}")
    print(f"v4 beats all 16 WHIR settings on first check {first}/{n}, bytes {size}/{n}")
    print(f"v4 beats Taylor on proving plus first check {taylor}/{n}")
    if archived:
        require((tradeoff, first, size, taylor) == (576, 69, 72, 62), "published counts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", nargs="?", type=Path, help="fresh full run, including statement digests")
    parser.add_argument("--out", type=Path, help="write three CSVs to a separate folder")
    args = parser.parse_args()
    archived = args.folder is None
    folder = ROOT / "measured" if archived else args.folder
    env = environment(folder, archived)
    reference = {(r["field"], r["seed"], r["method"]): r
                 for r in read_csv(ROOT.parent / "cst2-linux" / "reference.csv")}
    profiles = {}
    check_panel(folder, env, archived, reference, profiles, warmup=True)
    data = check_panel(folder, env, archived, reference, profiles, warmup=False)
    count = 4 * env["samples"]
    if archived:
        print(f"PASS {count} v4/Taylor reference lengths (numeric export, no statement or proof digests)")
    else:
        print(f"PASS matched statements and {count} v4/Taylor reference proofs (fresh run)")
    report(data, archived)
    tables(summarize(data, profiles), archived, args.out)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, csv.Error) as exc:
        raise SystemExit(f"FAIL {exc}") from exc
