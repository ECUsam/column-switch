# Reproducing the Linux comparison

The [two-table Linux suite](cst2-linux/) compares rational v4, P1 with two linear codes, Hybrid, WHIR-J8 and WHIR-C2. See the [Windows data](windows/) and [finite parameter certificates](certificates/). The [Tokyo numerical release](tokyo/) covers 576 measurements in two complete rounds, corresponding to [Rev5 Table 5](../paper/Rational_Switch_Rev5_Main.pdf#page=25) and [Figure 6](../paper/Rational_Switch_Rev5_Main.pdf#page=26).

Run these commands at the repository root with Python 3.12.

```sh
python -B benchmarks/tokyo/audit.py
python -B benchmarks/tokyo/paired_figure.py
```

## Earlier Hybrid study

Table and figure numbers in the remainder of this file refer to Rev3.

> **AI generated all original content.** Humans only set the research direction. [AI use disclosure, p. 21](../paper/Column_Switch_Hybrid_Rev3_Main.pdf#page=21)

From the repository root, run the following command with Python 3.12. It needs only the standard library.

```sh
python -B benchmarks/replay.py
```

[replay.py](replay.py) reads [Tokyo.zip](Tokyo.zip) and the [Figure 6 coordinates](linux_frontier.csv) directly. It checks the archive digest, verifies 112 process logs against the raw table, matches fixtures by field and seed, and recomputes [Table 4 and the four corresponding points in Figure 6(a)](../paper/Column_Switch_Hybrid_Rev3_Main.pdf). It runs no code from the archive.

## Reading the result

Both implementations used SHA-256, eight Linux workers and 2²⁰ input elements. The main trial used 28 seeds per field and scheme. Proving includes commitment, opening and work search. It excludes setup and public evaluation. Size includes the commitment. Memory is the median process peak RSS.

| Field | Scheme | Prove (ms) | Verify (ms) | Size (KiB) | RSS (MiB) |
| --- | --- | ---: | ---: | ---: | ---: |
| BabyBear | Hybrid | 14.26 | 0.675 | 96.60 | 49.9 |
| BabyBear | WHIR-J8 | 85.02 | 0.461 | 95.80 | 250.5 |
| KoalaBear | Hybrid | 14.15 | 0.659 | 96.46 | 49.9 |
| KoalaBear | WHIR-J8 | 85.38 | 0.450 | 96.08 | 250.5 |

The script divides WHIR-J8 proving time by Hybrid proving time **within each seed** and takes the median. The resulting speedups are 5.96× and 6.04×. The paired ratios are 4.25× and 4.32× when both provers pay setup once per opening. Brackets give the 9th and 20th ordered ratios out of 28. Each timing column has its own median, so the commitment and opening columns need not add up to the displayed total.

## Other trials and fresh timings

[Figure 6(b)](Column_Switch_Linux_Pareto.png) uses a separate trial (`direct`) for higher rates and Poseidon2. Its Hybrid observations are distinct from those in the main trial. WHIR-C2 assumes a capacity conjecture. Even with SHA-256 matched, the implementations differ in extension fields, transcript, serialization and work accounting. WHIR serialization and parsing fall outside its timers.

The separate trial gives the median WHIR-C2 to Hybrid proving ratios of 1.88× and 1.90×, or 1.35× and 1.37× when charging setup once on BabyBear and KoalaBear, respectively.

For **new timings**, follow “Fresh reproduction on Linux” in `Tokyo/README.md` inside Tokyo.zip. The drivers require a Rust toolchain and their pinned dependencies. Report new measurements separately from the archived medians.
