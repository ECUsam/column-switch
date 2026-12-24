# Rational Switch

**Lifting Exact Agreement Supports with Two Anchors** · Rev. 11.1 · 24 December 2026

[Read the paper](paper/Rational_Switch.pdf) · [Download PDF](https://raw.githubusercontent.com/ECUsam/column-switch/main/paper/Rational_Switch.pdf) · [Lean proof map](formal/rational/) · [Rust implementation](benchmarks/cst2-linux/base/src/protocol/rational.rs) · [Reproduce](#reproduce)

Rational Switch is a two-table multilinear polynomial commitment. Its verifier projects many encoded rows to one word. Projection can hide inconsistencies, and different openings can use different projections. **Why must all accepted openings of one commitment describe the same matrix?**

The 23-page public edition includes the main text and references. Appendix numbers refer to the full manuscript.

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

## What one switch saves

Standard v4 samples 72 head columns and 37 tail columns. It uses [shared authentication paths](benchmarks/cst2-linux/base/src/merkle.rs) and [31-bit packing](benchmarks/cst2-linux/base/src/wire31.rs). Its worst-case size including the commitment is **80,901 bytes**. [Compact](benchmarks/certificates/) doubles the tail length and lowers the cap to **77,966 bytes**.

**[Tokyo, Linux](benchmarks/tokyo/) · Table 2, p. 19.** Moving from the three-table Hybrid to v4 cuts median opening time on BabyBear from 12.02 to 5.49 ms. Commitment rises from 7.66 to 13.01 ms, absorbing most of that saving.

| Field | Method | Prove (ms) | Verify (ms) | Total (ms) | KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| BabyBear | **Rational v4** | 18.52 | 0.294 | 18.81 | 76.25 |
| | WHIR-J8 | 120.61 | 0.468 | 121.08 | 95.97 |
| | WHIR-C2 | 36.89 | 0.485 | 37.37 | 86.54 |
| KoalaBear | **Rational v4** | 18.54 | 0.293 | 18.84 | 76.11 |
| | WHIR-J8 | 120.68 | 0.457 | 121.14 | 96.13 |
| | WHIR-C2 | 36.75 | 0.471 | 37.22 | 86.50 |

The table reports medians over 48 matched inputs per field, each with $2^{20}$ elements, on four Xeon 6982P-C cores with eight threads. Proving includes commitment and opening. Verification averages 21 checks of one proof. Totals are formed per input. WHIR verifies in memory while v4 decodes bytes. J8 matches the head rate under a Johnson estimate. C2 assumes a capacity conjecture. The two implementations use different security models.

**[First verification, Windows](benchmarks/first/).** A separate Core Ultra 5 125H study timed the first check immediately after proving, with medians of 0.448 and 0.437 ms for v4. Across eight WHIR settings, J2-53 was the fastest Johnson choice by median proving time. Tokyo did not measure J2 or J4.

**[Linear heads](benchmarks/tokyo/paired_figure.py) · Figure 3, p. 20.** Taylor–RAA had the lowest median proving time in Tokyo. Charging one verification favored the RS head on 90 of 96 matched Tokyo inputs and 35 of 40 first-call inputs. These studies share seeds and are reported separately.

## Reproduce

Run from the repository root with Python 3.12 and its standard library.

```sh
python3 -B reproduce.py
```

This checks [file hashes](SHA256SUMS), [certificates](benchmarks/certificates/), 576 Tokyo records, 400 first-call records, the comparisons in §§4.2 and 6, the tables and 736 archived axiom reports. The public data pair by field and seed. Original logs with digests remain private.

<details>
<summary>Individual checks, fresh builds and pinned data</summary>

| Task | Command from the repository root |
| --- | --- |
| Recompute the local bounds and paired WHIR ratios | `python3 -B benchmarks/compare.py` |
| Print Table 2 and Figure 3 data | `python3 -B benchmarks/tokyo/audit.py --tex` and `python3 -B benchmarks/tokyo/paired_figure.py` |
| Regenerate two Standard proofs and check digests and tamper rejection | `python3 -B reproduce.py --rust` with Cargo and a native linker |
| Rebuild the Lean audit | `(cd formal/rational && lake exe cache get)` then `python3 -B reproduce.py --lean` with elan and Git |
| Collect fresh observations | [Linux driver](benchmarks/cst2-linux/) · [Windows first-call driver](benchmarks/first/#collect-a-fresh-panel) |

The paper pins the [Tokyo data and scripts](https://github.com/ECUsam/column-switch/tree/f9b1034623a51183c33da9fb4a260e13982e72b3/benchmarks/tokyo). The [Rev. 10 snapshot](https://github.com/ECUsam/column-switch/tree/9836be20621a0140d1dedb6a19c1ff83ba8c9bf1) also contains the first-call data and formalization. The [Rev. 11 snapshot](https://github.com/ECUsam/column-switch/tree/a228b1dbcf19f1655ac3e351aac48320537e8fc7) added the matched comparisons. Rev. 11.1 shortens the BEEP discussion on p. 12 and fixes the command typography on p. 21. The protocol parameters, Rust and Lean sources, and recorded measurements are unchanged.

</details>

**AI disclosure.** AI generated all original content, including the mathematics, proofs, code, figures, analysis and text. Humans set the research direction.
