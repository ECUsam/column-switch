# Rational Switch

> [!IMPORTANT]
> **AI generated all original content.** Humans only set the research direction. This includes the mathematics, proofs, code, analysis, figures and text. [Disclosure](paper/Rational_Switch_Rev5_Main.pdf#page=27)

## Two-Table Multilinear Commitments from Exact Agreement Supports

[**Paper · Rev5 · 28 pages**](paper/Rational_Switch_Rev5_Main.pdf) · [Readout in Lean](formal/switch/) · [Proof checks](review/) · [Rust](benchmarks/cst2-linux/) · [Tokyo data](benchmarks/tokyo/) · [Parameter checks](benchmarks/certificates/)

This paper was previously titled *Column Switch*. The implementation retains the original project name. No measurements or protocol parameters changed in Rev5.

A verifier opens a few columns of an encoded matrix. After a change of code, several messages can explain the next table. **Which one do the samples test?** The first reply selects a message before the head queries. Those queries change the equation being checked. A second reply certifies the same message after nine folds. Both replies can be checked against the same authenticated tail columns.

The proof combines a count over exact agreement sets and two anchors with the polynomial multiplier test of Anthropic, cited in §1. For the two-table construction see [Theorem 5.1](paper/Rational_Switch_Rev5_Main.pdf#page=14) and [Lemma 5.2](paper/Rational_Switch_Rev5_Main.pdf#page=17). The theorem assumes the stated scalar list bound and classical ideal-oracle model. Standard v4 has a worst-case cap of **80,901 bytes** including the commitment. The distinct Compact profile trades a larger tail for a **77,966-byte** cap. Only Standard represents v4 in Table 5.

### What changes when verification counts?

On an eight-vCPU Linux VM, Taylor–RAA proved fastest in both fields. Including one verification put v4 first in 90 of the 96 matched workloads. Adding setup as well put v4 first in all 96. The following entries are medians over 48 inputs per field, with $2^{20}$ entries per input. Proving includes commitment, opening and work search. Size includes the commitment. [Table 5](paper/Rational_Switch_Rev5_Main.pdf#page=25) and [Figure 6](paper/Rational_Switch_Rev5_Main.pdf#page=26) give the full breakdown.

| Method | BabyBear prove (ms) | Verify (ms) | KiB | KoalaBear prove (ms) | Verify (ms) | KiB |
|---|---:|---:|---:|---:|---:|---:|
| Rational v4 | 18.52 | **0.294** | **76.25** | 18.54 | **0.293** | **76.11** |
| Hybrid | 19.69 | 0.647 | 96.41 | 19.56 | 0.633 | 96.34 |
| P1 EAA | 18.19 | 2.148 | 86.99 | 18.48 | 2.316 | 87.02 |
| P1 Taylor–RAA | **17.44** | 1.776 | 102.17 | **17.69** | 1.998 | 102.17 |
| WHIR-J8 | 120.61 | 0.468 | 95.97 | 120.68 | 0.457 | 96.13 |
| WHIR-C2 | 36.89 | 0.485 | 86.54 | 36.75 | 0.471 | 86.50 |

The paired proving ratios for WHIR-C2 over v4 are 2.007× and 1.982×. Each process verifies one proof 21 times on one pinned worker. WHIR starts from a typed object and serializes separately. Column Switch verifies from bytes. J8 uses the Johnson bound, while C2 assumes a capacity conjecture. The [measurement notes](benchmarks/tokyo/) explain the different transcripts, timings and assumptions.

### What can be checked?

| Question | Entry point |
|---|---|
| Does the second reply certify the same readout? | [Seven Lean modules and 42 audited declarations](formal/switch/) · [Direct linkage](formal/switch/TailDirect.lean) |
| How do the local costs give 0.522? | [Four Lean inequalities](review/WorkLedger.lean) and [eight independent parameter checks](review/bounds.csv). The probability law and local charges are inputs. |
| What remains outside Lean? | The common rational representation is an input. The multiplier event, complete probability accounting and Rust execution remain outside the new development. The earlier Hybrid proof has its own scope. |
| Can I rebuild the table and figure? | [576 numerical records and replay](benchmarks/tokyo/) · [Windows replication](benchmarks/windows/) · [Full Linux run](benchmarks/cst2-linux/) |
| Which version produced the measurements? | [Frozen driver at 1356c13](https://github.com/ECUsam/column-switch/tree/1356c139f365606f1c19e99744ee4de0c98e765d/benchmarks/cst2-linux) · [Offline checks](#reproduction) |

The public PDFs include the main text and references. [Edition notes](paper/) map the theorem numbers between releases. The papers retain references to the private appendices. The Tokyo release contains numerical measurements only.

## Previous study · Hybrid Rev3

**Hybrid Rev3** · [Main text and references · 22 pages](paper/Column_Switch_Hybrid_Rev3_Main.pdf) · [Reproduction instructions](#reproduction)

This edition contains the main text and references only. References to appendices retain the numbering of the complete manuscript.

A prover encodes an entire table, yet opens only a few columns. A high-rate code saves work on the first operation but can make the second expensive. **Can the prover change codes as the message shrinks?**

Column Switch lets successive tables use different linear codes. Our three-table construction, **Hybrid**, uses a rate-1/4 Reed–Solomon head where encoding dominates. The two smaller tables use sparse mixtures of Reed–Solomon rows. More redundancy there saves queries and leaves more of the proof budget for the first table.

| Read or reproduce | Entry point |
|---|---|
| Work through one opening | [Illustrated guide · 8 pages](tutorial/Column_Switch_Illustrated.pdf) · [Python walkthrough](tutorial/) · [Tutorial ZIP](tutorial/Column_Switch_Tutorial.zip) |
| Paper | [Main text and references](paper/Column_Switch_Hybrid_Rev3_Main.pdf) · [Scope of this edition](paper/) |
| Rev3 Theorem 5.2 | [Lean review](formal/REVIEW.md) · [中文审阅指南](formal/REVIEW.zh-CN.md) |
| Hybrid on BabyBear and KoalaBear | [Rust implementation and tests](hybrid/) |
| Comparison with Plonky3 WHIR | [Recompute Table 4](benchmarks/) · [Figure 6 data](benchmarks/linux_frontier.csv) |

### How the recursive switch preserves the claim

**Which columns agree?** A random projection can hide inconsistencies. We weight each exact agreement set by the probability of hiding its residual space. This lifts scalar list bounds to matrix claims on the same columns. Two independently sampled anchors let the Hybrid extractor use this bound without enumerating the list (§4.1).

**When is a candidate fixed?** The prover sends the cubic coefficient of a quartic before the verifier samples columns. Sampling changes the equation but leaves that coefficient intact. Theorem 4.4 proves that degree four is minimal for a separating invariant linear readout in the affine-fold model of §4.2.

Run `python -B tutorial/run.py --compare` to change one sampled column in a small example over $\mathbb{F}_{23}$. The first three coefficients change while $g_3$ and $g_4$ stay fixed. The [walkthrough](tutorial/) uses only the Python standard library.

[**Rev3 Theorem 5.2**](formal/REVIEW.md) gives a deterministic straight-line extractor without a general proximity-gap assumption. Fix Hybrid on BabyBear or KoalaBear and the public seed before oracle access. In the classical model with a shared ideal compression function and an independent ideal permutation, the extraction error is below $0.843751 t/2^{128}$ for $1 \le t \le 2^{128}$. The work budget includes setup and verification.

The [Lean 4 development](formal/) verifies the typed experiment under explicit execution assumptions. The [review guide](formal/REVIEW.md) identifies the assumptions that connect the model to the protocol. The [Rust framing test](hybrid/wide/tests/hybrid_framing.rs) replays an honest proof. The parser and concrete hash primitives remain outside the proof.

### Hybrid and Plonky3 WHIR in Rev3

Table 4 of Rev3 compares Hybrid with WHIR-J8, the fastest Johnson schedule we tested below a median size of 100 KiB. Both use SHA-256 on eight Linux workers with $2^{20}$ field elements. Each row reports medians over 28 runs. Proving includes commitment, opening and work search, with setup measured separately. Size includes the commitment.

| Field | Scheme | Prove (ms) | Verify (ms) | Size (KiB) | Peak RSS (MiB) |
|---|---|---:|---:|---:|---:|
| BabyBear | **Hybrid** | **14.26** | 0.675 | 96.60 | **49.9** |
| BabyBear | WHIR-J8 | 85.02 | **0.461** | 95.80 | 250.5 |
| KoalaBear | **Hybrid** | **14.15** | 0.659 | 96.46 | **49.9** |
| KoalaBear | WHIR-J8 | 85.38 | **0.450** | 96.08 | 250.5 |

The median paired proving speedups were **5.96×** on BabyBear and **6.04×** on KoalaBear. Including setup once per opening reduces these ratios to 4.25× and 4.32×. Hybrid used about one fifth of the peak memory. Verification took about 0.21 ms longer.

[![Proving time against proof size for BabyBear and KoalaBear, with separate panels for the main and supplementary trials](benchmarks/Column_Switch_Linux_Pareto.png)](benchmarks/Column_Switch_Linux_Pareto.png)

*Figure 6.* Lower points prove faster. Points farther left send fewer bytes. In the separate trial in panel (b), Hybrid proved about 1.9× as fast as WHIR-C2, which assumes a capacity conjecture. C2 sent fewer bytes and verified faster. P2 marks Poseidon2. See the [data guide](benchmarks/) for the controls and trial design.

## Reproduction

From the repository root, use Python 3.12 with the standard library.

```sh
python -B benchmarks/tokyo/audit.py  # Rev5 Table 5, both rounds and the paired comparisons
python -B benchmarks/replay.py       # Rev3 Table 4 from 112 Linux logs
python -B reproduce.py --check       # Verify the distributed files
python -B reproduce.py               # Replay the numerical checks and inspect recorded Lean audits
```

For a fresh six-way run, follow the [Linux instructions](benchmarks/cst2-linux/). To recheck the new algebra use [Lean 4.36](formal/switch/#recheck). For the earlier study, see the [Rust tests](hybrid/), [Lean build](formal/README.md#reproduction) and [benchmark instructions](benchmarks/). The offline replay checks existing records.

The [archive](archive/) preserves the earlier Goldilocks implementation and a code-only Rust snapshot.
