# Rational Switch

**Lifting Exact Agreement Supports with Two Anchors** · Rev. 11.2 · 26 December 2026

[Read the paper](paper/Rational_Switch.pdf) · [Download PDF](https://raw.githubusercontent.com/ECUsam/column-switch/main/paper/Rational_Switch.pdf) · [Lean proof map](formal/rational/) · [Rust implementation](benchmarks/cst2-linux/base/src/protocol/rational.rs) · [WHIR data](benchmarks/rates/) · [Reproduce](#reproduce)

Rational Switch is a two-table multilinear polynomial commitment. Its verifier projects many encoded rows to one word. Projection can hide inconsistencies, and different openings can use different projections. **Why must all accepted openings of one commitment describe the same matrix?**

This repository contains the 23-page edition by Yanzhao Wang, with the main text on pp. 1–21 and references on pp. 22–23. Appendix numbers refer to the full manuscript.

**New in Rev. 11.2.** [Comparing 16 Plonky3 WHIR settings](#how-the-whir-rate-schedule-changes-the-comparison) puts Standard close to the fastest tested Johnson setting in proving time, with about one quarter of its communication. The fastest capacity-based setting proves faster and sends more bytes.

## From one projected word to one matrix

**1. Keep the exact matches (§4.1, pp. 8–11).** On the exact set $S$ of matching columns, apply each linear relation among generator rows to the received columns. The resulting errors span a space of dimension $d(S)$. A matrix explains all of $S$ exactly when $d(S)=0$.

[Theorem 4.1](formal/rational/Projection.lean) counts each attainable support once. If any $T$ rows span the message space, the scalar list size at $T$ matches is at most $L$, and $q>n-T$, then

$$
\sum_{S:\,|S|\ge T} q^{-d(S)} \le \frac{L}{1-(n-T)/q}.
$$

Each weight is the probability that a projection over the base field of size $q$ erases those errors. Over a cubic extension the bound controls dimensions two and higher, even for a candidate chosen after projection.

**2. Use two anchors (§4.1).** In dimension one, many supports can share one residual direction. The prover answers two evaluations before seeing the projection. [Lemma 4.2](formal/rational/MotherTable.lean) bounds the number of distinct directions compatible with any pair of responses. The [same anchors](formal/rational/MotherProjection.lean) distinguish the candidate matrices across openings.

**3. Fix the message before sampling (§5, pp. 13–18).** The head holds the encoded matrix. A shorter tail encodes its projection. With good multipliers and enough matches, [polynomial division](formal/rational/GoodUnique.lean) fixes the projected message before the verifier samples the head. A [second reply](formal/rational/TailDirect.lean) checks the result of nine folds. Both replies use the same tail sample. Protocol 1 is on p. 15 and offline extraction begins on p. 16.

[Anthropic’s Note 12](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000012-pq-zcash/notes/short-proofs/reed-solomon-polynomial-multipliers.md) supplies the multiplier tests, rational readout, compiler and shared-sample order. Rational Switch connects this tail to an independently chosen linear head through the lifting argument above.

<details>
<summary>§4.2 · How much follows from earlier work? (pp. 11–12)</summary>

For BabyBear Standard, all four arguments bound the same failure event for one fixed table and one draw of the two-anchor protocol.

| Argument | $-\log_2$ of local upper bound |
| --- | ---: |
| Support mass alone | 80.72 |
| [DKT affine agreement](https://eprint.iacr.org/2026/2056) | 103.66 |
| Direct anchored lifting | 141.44 |
| [BEEP, Eq. (7)](https://eprint.iacr.org/2026/2930) for the rank-one term | 141.44 |

A random-line reduction to BEEP recovers the same rounded bound for these parameters. The last two rows share the higher-dimensional argument. [Recompute the four bounds](benchmarks/compare.py). The full theorem also accounts for adaptive queries, the tail and shared oracles.

</details>

## Theorem 5.1 and its scope (p. 13)

Fix the field, profile, identifier and public seed before oracle access. Given the scalar list bound, the classical experiment with shared ideal compression and an independent ideal permutation satisfies $\Pr[\mathsf{Bad}_2] < 0.522\,t/2^{128}$ for $1\le t\le 2^{128}$. Outside this event a deterministic straight-line extractor recovers the same matrix from every accepted opening of a commitment.

[Paper.experiment](formal/rational/PaperExperiment.lean) checks the finite typed experiment, including [adaptive composition](formal/rational/PaperTransfer.lean) and [offline extraction](formal/rational/PaperReadout.lean). The [proof map](formal/rational/#scope-of-the-check) explains the paper arguments for framing, multiproof expansion, permutation coupling and the time limit. Rust and concrete hash functions lie outside this theorem.

## How the WHIR rate schedule changes the comparison

[Data and protocol for the comparison](benchmarks/rates/) · [All 18 methods](benchmarks/rates/summary/summary.csv) · [Paired ratios](benchmarks/rates/summary/pairs.csv) · [WHIR settings](benchmarks/rates/summary/profiles.csv)

Each process commits to one dense table of $2^{20}$ base-field entries and opens at one 20-coordinate base-field point embedded in the extension. The table below shows medians over 36 inputs per field on a Windows 11 Core Ultra 5 125H. Eight workers prove, then one pinned worker verifies. **Prove** includes commitment and opening. **First check** is the first verification immediately afterward. **KiB** includes the commitment.

| Field | Method | Prove (ms) | First check (ms) | KiB |
| --- | --- | ---: | ---: | ---: |
| BabyBear | **Rational v4 Standard** | 25.05 | 0.379 | 76.3 |
| BabyBear | WHIR J2-53-F | 24.88 | 1.315 | 317.2 |
| BabyBear | WHIR C2-53-F | 21.88 | 0.821 | 179.4 |
| KoalaBear | **Rational v4 Standard** | 24.94 | 0.355 | 76.1 |
| KoalaBear | WHIR J2-53-F | 24.95 | 1.191 | 317.6 |
| KoalaBear | WHIR C2-53-F | 22.08 | 0.841 | 179.4 |

The fastest tested WHIR settings in each family were the same in both 18-input blocks. Both start at rate $1/2$, fold five variables and then three per round, and keep the rate fixed (F). We divide WHIR by v4 **on each matched input** before taking the median. Dividing the table medians can give a different number.

- **Johnson estimate.** J2-53-F took about as long as v4. The paired proving-time ratios were 1.006 and 1.011 for BabyBear and KoalaBear. Its byte ratios were 4.16 and 4.17.
- **Capacity conjecture.** C2-53-F took 10–11% less proving time and sent 2.35 and 2.36 times as many bytes. It proved faster on 33 and 31 of 36 inputs.
- **Communication and first check.** v4 sent fewer bytes than all 16 WHIR settings on 72 of 72 inputs and verified faster on the first call on 69 of 72.

Across all 576 matched changes from automatic (A) to fixed (F) rates, WHIR proved faster and sent more bytes. For J8 with folds 53, the paired proving-time ratios fell from 8.92 to 1.92 and from 8.88 to 1.95 on this host. WHIR uses degree-eight challenges, verifies in memory and serializes outside the timers. Standard uses degree-six challenges, writes packed bytes during opening and decodes them during verification. The transcripts and work budgets differ. These comparisons establish no security equivalence.

## What one switch saves

Standard samples 72 head columns and 37 tail columns. It uses [shared authentication paths](benchmarks/cst2-linux/base/src/merkle.rs) and [31-bit packing](benchmarks/cst2-linux/base/src/wire31.rs). Its worst-case size including the commitment is **80,901 bytes**. [Compact](benchmarks/certificates/) doubles the tail length and lowers the cap to **77,966 bytes**.

**[Tokyo, Linux](benchmarks/tokyo/) · Table 2, p. 19.** On BabyBear, moving from Hybrid to v4 cuts median opening time from 12.02 to 5.49 ms. Commitment rises from 7.66 to 13.01 ms. The Tokyo study used four Xeon 6982P-C cores, eight threads and 48 inputs per field. It tested only two WHIR settings, both with automatic rates.

| Tokyo median proving time (ms) | BabyBear | KoalaBear |
| --- | ---: | ---: |
| Rational v4 Standard | 18.52 | 18.54 |
| WHIR J8-53-A | 120.61 | 120.68 |
| WHIR C2-53-A | 36.89 | 36.75 |

The Tokyo paired time ratios of 6.510 and 6.501 for J8, and 2.007 and 1.982 for C2, apply only to these automatic schedules on that machine. The [older first-call study](benchmarks/first/) also used automatic rates throughout. Each study has its own timings and denominator.

**[Linear heads](benchmarks/tokyo/paired_figure.py) · Figure 3, p. 20.** Taylor–RAA had the lowest median proving time in Tokyo. Comparing v4 with Taylor–RAA, adding the mean of 21 checks favored v4 on 90 of 96 Tokyo inputs. Adding the first check favored v4 on 62 of 72 inputs in the new Windows study.

## Reproduce

From a clean checkout, run with Python 3.12 and its standard library. On Windows, use `python` in place of `python3`.

```sh
python3 -B reproduce.py
```

This checks the [file hashes](SHA256SUMS), [certificates](benchmarks/certificates/), 736 archived Lean axiom reports and three separate sets of measurements. It neither builds Rust nor reruns timed experiments by default.

| Study | Scored processes | Independent replay |
| --- | ---: | --- |
| [Rev. 11.2, 16 WHIR settings](benchmarks/rates/) | 1,296 | `python3 -B benchmarks/rates/audit.py` |
| [Tokyo, Table 2](benchmarks/tokyo/) | 576 | `python3 -B benchmarks/tokyo/audit.py --tex` |
| [Historical first checks](benchmarks/first/) | 400 | `python3 -B benchmarks/first/analyze.py --numeric benchmarks/first/local benchmarks/cst2-linux generated` |

The public timing files pair runs by field and seed. The [fresh-run instructions](benchmarks/rates/#collect-a-fresh-panel) also cover input and proof digest checks. Original process logs stay private.

<details>
<summary>Additional checks and pinned revisions</summary>

| Task | Command from the repository root |
| --- | --- |
| Recompute §4.2 and the two automatic-rate comparisons | `python3 -B benchmarks/compare.py` |
| Print the paired observations behind Figure 3 | `python3 -B benchmarks/tokyo/paired_figure.py` |
| Regenerate two Standard proofs and check digests and tamper rejection | `python3 -B reproduce.py --rust` with Cargo and a native linker |
| Rebuild the Lean audit | `(cd formal/rational && lake exe cache get)` then `python3 -B reproduce.py --lean` with elan and Git |
| Collect fresh observations | [16-setting comparison](benchmarks/rates/#collect-a-fresh-panel) · [Tokyo driver](benchmarks/cst2-linux/) · [Earlier first-call driver](benchmarks/first/#collect-a-fresh-panel) |

[Tokyo archive](https://github.com/ECUsam/column-switch/tree/f9b1034623a51183c33da9fb4a260e13982e72b3/benchmarks/tokyo) · [Rev. 10](https://github.com/ECUsam/column-switch/tree/9836be20621a0140d1dedb6a19c1ff83ba8c9bf1) · [Rev. 11](https://github.com/ECUsam/column-switch/tree/a228b1dbcf19f1655ac3e351aac48320537e8fc7) · [Rev. 11.1](https://github.com/ECUsam/column-switch/tree/84d8dac338a468ae4a14b4b5256b53f9c122b2dc)

Rev. 11.2 leaves the protocol parameters, original Rust and Lean sources, and earlier measurements unchanged. The new driver instruments copies of the original crates.

</details>

**AI disclosure.** Yanzhao Wang and AI developed the research idea together. AI performed the majority of the research, including mathematical derivations, formal verification, implementation, experiments, analysis, and manuscript preparation.
