"""Rebuild the six paired intervals in the paper using raw.csv only."""
import csv
from decimal import Decimal
from pathlib import Path
from statistics import median


def intervals():
    with (Path(__file__).parent / "raw.csv").open(encoding="ascii", newline="") as f:
        raw = list(csv.DictReader(f))
    pool = {(r["field"], int(r["seed"]), r["method"]): r for r in raw}
    if len(raw) != 576 or len(pool) != 576:
        raise ValueError("bad run count or duplicate key")
    for i, (metric, label) in enumerate([
        ("prove_ms", "$P$"), ("online_ms", "$P+V$"), ("all_ms", "$S+P+V$")
    ]):
        for j, (field, name) in enumerate([("baby", "BabyBear"), ("koala", "KoalaBear")]):
            delta = sorted(Decimal(pool[field, seed, "taylor"][metric])
                           - Decimal(pool[field, seed, "v4"][metric])
                           for seed in range(72100, 72148))
            wins = sum(d > 0 for d in delta)
            points = (delta[0], delta[11], median(delta), delta[35], delta[-1])
            yield (4.0 - 1.62 * i - 0.56 * j, label if not j else "", name, wins, *points)


def main():
    counts = []
    for y, label, field, wins, lo, q1, med, q3, hi in intervals():
        counts.append(wins)
        print(f"\\pairedrow{{{y:.2f}}}{{{label}}}{{{field}}}{{{wins}}}"
              f"{{{lo:.6f}}}{{{q1:.6f}}}{{{med:.6f}}}{{{q3:.6f}}}{{{hi:.6f}}}")
    if counts != [0, 0, 44, 46, 48, 48]:
        raise ValueError("paired counts disagree with the text")


if __name__ == "__main__":
    main()

