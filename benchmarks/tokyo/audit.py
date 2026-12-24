"""Recompute the published Tokyo tables from the numeric observations."""
import argparse
import csv
from decimal import Decimal
from math import ceil
from pathlib import Path
import re
from statistics import median

ROOT = Path(__file__).resolve().parent
FIELDS = ("baby", "koala")
METHODS = ("eaa", "taylor", "v4", "hybrid", "J8", "C2")
WHIR = ("J8", "C2")
TIMES = ("setup_ms", "commit_ms", "open_ms", "prove_ms", "verify_ms",
         "online_ms", "setup_prove_ms", "all_ms")
STAGES = ("head_ms", "head_encode_ms", "head_tree_ms", "tail_encode_ms",
          "tail_tree_ms", "projection_ms", "transpose_ms", "direction_ms", "pow_ms")
KEYS = ("field", "method", "seed", "slot") + TIMES + (
    "proof_bytes", "inclusive_bytes", "peak_MiB") + STAGES
BATCHES = (("pooled", 72100, 72148), ("first", 72100, 72124), ("second", 72124, 72148))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def schedule():
    for _, start, stop in BATCHES[1:]:
        for seed in range(start, stop):
            i = seed - start
            for field in FIELDS[::(-1 if i % 2 else 1)]:
                shift = i + (3 if field == "koala" else 0)
                for slot, offset in enumerate((0, 1, 5, 2, 4, 3)):
                    yield field, METHODS[(shift + offset) % 6], seed, slot


def observations():
    with (ROOT / "raw.csv").open(encoding="ascii", newline="") as f:
        reader = csv.DictReader(f)
        require(tuple(reader.fieldnames) == KEYS, "raw column list")
        raw = list(reader)
    order = list(schedule())
    require(len(raw) == len(order) == 576, "expected 576 observations")
    groups = {(field, method): {} for field in FIELDS for method in METHODS}
    for row, (field, method, seed, slot) in zip(raw, order):
        key = f"{field} {method} {seed}"
        require(tuple(row) == KEYS, key)
        require([row[k] for k in KEYS[:4]] == [field, method, str(seed), str(slot)], key)
        omitted = STAGES if method in WHIR else ("inclusive_bytes",)
        values = {}
        for k in KEYS[4:]:
            x = row[k]
            if k in omitted:
                require(x == "", f"unexpected {k} in {key}")
                continue
            fmt = r"[0-9]+" if k.endswith("_bytes") else r"[0-9]+(?:\.[0-9]{1,6})?"
            require(re.fullmatch(fmt, x) and Decimal(x) > 0, f"{k} in {key}")
            values[k] = Decimal(x)
        v = values
        require(v["prove_ms"] == v["commit_ms"] + v["open_ms"], key)
        require(v["online_ms"] == v["prove_ms"] + v["verify_ms"], key)
        require(v["setup_prove_ms"] == v["setup_ms"] + v["prove_ms"], key)
        require(v["all_ms"] == v["setup_ms"] + v["online_ms"], key)
        if method in WHIR:
            require(v["inclusive_bytes"] == v["proof_bytes"] + 35, key)
        else:
            require(v["head_ms"] == v["head_encode_ms"] + v["head_tree_ms"], key)
            v["tail_ms"] = v["tail_encode_ms"] + v["tail_tree_ms"]
        group = groups[field, method]
        require(seed not in group, "duplicate " + key)
        # The original driver converted integer nanoseconds to floating point
        # milliseconds before taking medians. Match that rounding convention.
        group[seed] = {k: float(x) for k, x in values.items()}
    return groups


def rank(xs, pct):
    return sorted(xs)[ceil(len(xs) * pct / 100) - 1]


def describe(rows, keys):
    result = {}
    for key in keys:
        xs = [r[key] for r in rows]
        result[key] = round(median(xs), 6)
        result["p95_" + key] = round(rank(xs, 95), 6)
    return result


def compare(a, b, key):
    xy = [(x[key], y[key]) for x,y in zip(a,b)]
    ratios = [x/y for x,y in xy]
    return dict(median_baseline_over_variant=round(median(ratios), 6),
                p25=round(rank(ratios, 25), 6), p75=round(rank(ratios, 75), 6),
                paired_reduction_pct=round(median(100*(x-y)/x for x,y in xy), 4),
                paired_delta=round(median(y-x for x,y in xy), 6),
                variant_wins=sum(y < x for x,y in xy), ties=sum(x == y for x,y in xy))


def tables():
    data = observations()
    summary, rounds, pairs, stages = [], [], [], []
    for batch, start, stop in BATCHES:
        for field in FIELDS:
            groups = {m: [data[field,m][i] for i in range(start, stop)] for m in METHODS}
            for method, rows in groups.items():
                tag = dict(field=field, method=method, n=len(rows))
                stats = describe(rows, TIMES + ("proof_bytes", "peak_MiB"))
                stats["proof_KiB"] = round(stats["proof_bytes"] / 1024, 6)
                stats["max_proof_bytes"] = int(max(x["proof_bytes"] for x in rows))
                stats["verify_over_075"] = sum(x["verify_ms"] > .75 for x in rows)
                if batch == "pooled":
                    summary.append(dict(**tag, **stats))
                else:
                    rounds.append(dict(batch=batch, **tag, **stats))
                if method not in WHIR:
                    stages.append(dict(batch=batch, **tag,
                                       **describe(rows, STAGES + ("tail_ms",))))
                for variant, other in groups.items():
                    if method == variant:
                        continue
                    for metric in TIMES + ("proof_bytes", "peak_MiB"):
                        pairs.append(dict(batch=batch, field=field, variant=variant,
                                          baseline=method, metric=metric, n=len(rows),
                                          **compare(rows, other, metric)))
    return {"summary.csv": summary, "rounds.csv": rounds, "pairs.csv": pairs,
            "stages.csv": stages}


def tex_rows(rows):
    """Produce the complete body of Table 2, including per-column minima."""
    fields = {"baby": "BabyBear", "koala": "KoalaBear"}
    methods = {"v4": "Rational v4", "hybrid": "Hybrid", "eaa": "P1 EAA",
               "taylor": "P1 Taylor--RAA", "J8": "WHIR-J8", "C2": "WHIR-C2"}
    columns = ("commit_ms", "open_ms", "prove_ms", "verify_ms", "p95_verify_ms",
               "online_ms", "all_ms", "proof_KiB", "peak_MiB")
    for field, label in fields.items():
        group = {r["method"]: r for r in rows if r["field"] == field}
        if field != "baby":
            yield r"\midrule"
        yield r"\multicolumn{10}{@{}l}{\textit{" + label + r"}}\\"
        minima = {k: min(float(r[k]) for r in group.values()) for k in columns}
        for method, title in methods.items():
            cells = [title]
            for k in columns:
                v = float(group[method][k])
                precision = 3 if k in ("verify_ms", "p95_verify_ms") else 2
                cell = f"{v:.{precision}f}"
                cells.append(r"\textbf{" + cell + "}" if v == minima[k] else cell)
            yield " & ".join(cells) + r"\\"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--tex", action="store_true", help="print TeX table body after validation")
    args = cli.parse_args()
    result = tables()
    for name, rows in result.items():
        with (ROOT/name).open(encoding="ascii", newline="") as f:
            reader = csv.DictReader(f)
            require(reader.fieldnames == list(rows[0]), name)
            require(list(reader) == [{k:str(v) for k,v in r.items()} for r in rows],
                    f"{name} differs from recomputed statistics")
    if args.tex:
        print("\n".join(tex_rows(result["summary.csv"])))
    else:
        print("PASS 576 numeric observations, 48 seeds per method and field")
        for k, rows in result.items():
            print(f"PASS {k} ({len(rows)} rows)")


if __name__ == "__main__":
    main()
