# Rational Switch

**Lifting Exact Agreement Supports with Two Anchors** · Rev. 10 · 24 December 2026

[Read the paper](paper/Rational_Switch.pdf) · [Download PDF](https://raw.githubusercontent.com/ECUsam/column-switch/main/paper/Rational_Switch.pdf) · [Lean proof map](formal/rational/) · [Rust implementation](benchmarks/cst2-linux/base/src/protocol/rational.rs) · [Reproduce](#reproduce)

**When do all accepted openings of one commitment describe the same matrix?** A verifier projects many rows to a single word. Even if that word has a good explanation, projection may have hidden inconsistencies between the rows.

## The argument

1. **Keep the entire agreement set.** For each exact set of matching columns, count the independent relations among generator rows that fail on the received columns. When this dimension is zero, the projected message lifts to a matrix on that same set. A weighted count controls dimensions two and higher.
2. **Handle dimension one with two anchors.** The two evaluations bound how many directions can pass through any pair of responses. They also distinguish the candidate matrices, so successful lifts agree across openings of the same commitment.
3. **Apply the lifting theorem to two tables.** On the good multiplier event, enough joint matches let the extractor recover a unique projected message from the first reply and the registered tail. The message is fixed before the head sample changes the weights. After nine folds, a second reply certifies the residual message. Both replies use one sample of tail columns.

The first two steps are the focus of §4. For the third, §5 uses [Anthropic’s Note 12, Theorems 1–3 and §8](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000012-pq-zcash/notes/short-proofs/reed-solomon-polynomial-multipliers.md). That work supplies the multiplier test, polynomial-division readout, compiler, second-polynomial test and query order, including the shared sample.

The public PDF contains the main text and references. Appendix numbers refer to the full manuscript. The online protocol is on p. 13. The offline extractor begins on p. 14.

| Paper | Question | Source |
| --- | --- | --- |
| §4, pp. 7–10 | Why does a projection lift? | [Exact supports](formal/rational/Projection.lean) · [Two anchors](formal/rational/MotherTable.lean) · [Uniqueness](formal/rational/MotherProjection.lean) |
| §5, pp. 11–16 | What fixes the message, including at poles? | [Good multipliers](formal/rational/GoodRS.lean) · [Division](formal/rational/GoodUnique.lean) · [Folding](formal/rational/TailDirect.lean) |
| §5.3, pp. 14–16 | How are adaptive openings and extraction charged? | [Acceptance](formal/rational/PaperTruth.lean) · [Joint bound](formal/rational/PaperTransfer.lean) · [Readout](formal/rational/PaperReadout.lean) · [Final theorem](formal/rational/PaperExperiment.lean) |

**Theorem 5.1.** Fix the field, profile, identifier and public seed before oracle access. Given the scalar list bound, the classical experiment with shared ideal compression and an independent ideal permutation satisfies $\Pr[\mathsf{Bad}_2] < 0.522\,t/2^{128}$ for $1\le t\le 2^{128}$. Outside this event a deterministic straight-line extractor recovers the same matrix from every accepted opening of the commitment.

The [Lean theorem](formal/rational/PaperExperiment.lean) is `RationalSwitch.Paper.experiment`. It checks the finite decoded experiment, including offline extraction failure and the permutation charge. The [proof map](formal/rational/#scope-of-the-check) identifies the paper arguments still needed for byte framing, multiproof expansion, coupling and the time limit. The result assumes a scalar list bound and does not certify the Rust binary or concrete hashes.

## Standard v4

The [Rust protocol](benchmarks/cst2-linux/base/src/protocol/rational.rs) uses [shared authentication paths](benchmarks/cst2-linux/base/src/merkle.rs) and [31-bit packing](benchmarks/cst2-linux/base/src/wire31.rs). Standard samples 72 head columns and 37 tail columns. Its worst-case size, including the commitment, is **80,901 bytes**. [Compact](benchmarks/certificates/) doubles the tail length and lowers the cap to **77,966 bytes**. The table uses Standard.

| Field | Method | Prove (ms) | Verify (ms) | Total (ms) | KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| BabyBear | **Rational v4** | 18.52 | 0.294 | 18.81 | 76.25 |
| | WHIR-J8 | 120.61 | 0.468 | 121.08 | 95.97 |
| | WHIR-C2 | 36.89 | 0.485 | 37.37 | 86.54 |
| KoalaBear | **Rational v4** | 18.54 | 0.293 | 18.84 | 76.11 |
| | WHIR-J8 | 120.68 | 0.457 | 121.14 | 96.13 |
| | WHIR-C2 | 36.75 | 0.471 | 37.22 | 86.50 |

**[Tokyo, Linux](benchmarks/tokyo/).** Table 2 reports medians over 48 matched inputs of $2^{20}$ elements per field on a Xeon 6982P-C with four physical cores and eight threads. Proving includes commitment and opening. Verification is the process mean over 21 checks of one proof. Totals are formed per process before taking medians. WHIR verifies in memory, while v4 decodes bytes. J8 uses a Johnson estimate and C2 assumes a capacity conjecture. The security models differ.

**[First call, Windows](benchmarks/first/).** A separate Core Ultra 5 125H study measured the first verification immediately after proving. Standard medians were 0.448 ms on BabyBear and 0.437 ms on KoalaBear. The study covers eight WHIR configurations. It excludes startup and leaves caches in their post-proving state.

Taylor–RAA had the lowest median proving time in Tokyo. Adding one verification favored v4 over Taylor–RAA on 90 of 96 matched inputs in Tokyo and 35 of 40 in the first-call study. The two studies share some seeds and are reported separately.

## Reproduce

From the repository root with Python 3.12 and its standard library, run

```sh
python3 -B reproduce.py
```

This checks [file hashes](SHA256SUMS), [parameter certificates](benchmarks/certificates/), 576 Tokyo records, 400 first-call records, the derived tables and 736 archived axiom reports. Public timing records pair by field and seed. The replay checks 384 and 80 reference lengths respectively. The original timing logs with digests remain private.

| Task | Command from the repository root |
| --- | --- |
| Print Table 2 and Figure 3 data | `python3 -B benchmarks/tokyo/audit.py --tex` and `python3 -B benchmarks/tokyo/paired_figure.py` |
| Regenerate two Standard proofs and check digests and tamper rejection | `python3 -B reproduce.py --rust` with Cargo and a native linker |
| Rebuild the Lean audit | `(cd formal/rational && lake exe cache get)` then `python3 -B reproduce.py --lean` with elan and Git |
| Collect fresh observations | [Linux driver](benchmarks/cst2-linux/) · [Windows first-call driver](benchmarks/first/#collect-a-fresh-panel) |

The paper pins the [Tokyo data and scripts](https://github.com/ECUsam/column-switch/tree/f9b1034623a51183c33da9fb4a260e13982e72b3/benchmarks/tokyo). This revision retains those files and the frozen Rust sources.

**AI disclosure.** AI generated all original content, including the mathematics, proofs, code, figures, analysis and text. Humans set the research direction.
