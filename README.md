# Column Switch

> [!IMPORTANT]
> **Predominantly AI-generated work**  
> Generative AI produced most of the mathematics, code, experimental analysis, figures and text. [AI use disclosure, p. 21](paper/Column_Switch_Hybrid_Rev3_Main.pdf#page=21)

**Multilinear Commitments from Exact Agreement Supports**

**Hybrid Rev3** · [Main paper · 22 pages](paper/Column_Switch_Hybrid_Rev3_Main.pdf) · [Full paper · 96 pages](paper/Column_Switch_Hybrid_Rev3.pdf) · [Reproduction package](paper/Column_Switch_Hybrid_Rev3.zip)

A prover encodes an entire table, yet opens only a few columns. A high-rate code saves work on the first operation but can make the second expensive. **Can the prover change codes as the message shrinks?**

Column Switch lets successive tables use different linear codes. Our three-table construction, **Hybrid**, uses a rate-1/4 Reed–Solomon head where encoding dominates. The two smaller tables use sparse mixtures of Reed–Solomon rows. More redundancy there saves queries and leaves more of the proof budget for the first table.

| Read or reproduce | Entry point |
|---|---|
| Work through one opening | [Illustrated guide · 8 pages](tutorial/Column_Switch_Illustrated.pdf) · [Python walkthrough](tutorial/) · [Tutorial ZIP](tutorial/Column_Switch_Tutorial.zip) |
| Paper and sources | [LaTeX and build instructions](paper/) · [Appendices](paper/Column_Switch_Hybrid_Rev3_Appendices.pdf) |
| Theorem 5.2 | [Lean review](formal/REVIEW.md) · [中文审阅指南](formal/REVIEW.zh-CN.md) · [Appendix D.3](paper/Column_Switch_Hybrid_Rev3_D3.pdf) |
| Hybrid on BabyBear and KoalaBear | [Rust implementation and tests](hybrid/) |
| Comparison with Plonky3 WHIR | [Recompute Table 4](benchmarks/) · [Figure 6 data](benchmarks/linux_frontier.csv) |

## How a switch preserves the claim

**Which columns agree?** A random projection can hide inconsistencies. We weight each exact agreement set by the probability of hiding its residual space. This lifts scalar list bounds to matrix claims on the same columns. Two independently sampled anchors let the Hybrid extractor use this bound without enumerating the list (§4.1).

**When is a candidate fixed?** The prover sends the cubic coefficient of a quartic before the verifier samples columns. Sampling changes the equation but leaves that coefficient intact. Theorem 4.4 proves that degree four is minimal for a separating invariant linear readout in the affine-fold model of §4.2.

Run `python -B tutorial/run.py --compare` to change one sampled column in a small example over $\mathbb{F}_{23}$. The first three coefficients change while $g_3$ and $g_4$ stay fixed. The [walkthrough](tutorial/) uses only the Python standard library.

[**Theorem 5.2**](formal/REVIEW.md) gives a deterministic straight-line extractor without a general proximity-gap assumption. Fix Hybrid on BabyBear or KoalaBear and the public seed before oracle access. In the classical model with a shared ideal compression function and an independent ideal permutation, the extraction error is below $0.843751 t/2^{128}$ for $1 \le t \le 2^{128}$. The work budget includes setup and verification.

The [Lean 4 development](formal/) verifies the typed experiment under explicit execution assumptions. [Lemmas D.3 and D.4](paper/Column_Switch_Hybrid_Rev3_D3.pdf) justify those assumptions by hand. [Appendix H.1](paper/tex/Column_Switch_Revised.tex#L3620-L3657) connects the arguments to the Lean statements. The [Rust framing test](hybrid/wide/tests/hybrid_framing.rs) replays an honest proof. The parser and concrete hash primitives remain outside the proof.

## Hybrid and Plonky3 WHIR

Table 4 compares Hybrid with WHIR-J8, the fastest Johnson schedule we tested below a median size of 100 KiB. Both use SHA-256 on eight Linux workers with $2^{20}$ field elements. Each row reports medians over 28 runs. Proving includes commitment, opening and work search, with setup measured separately. Size includes the commitment.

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
python -B benchmarks/replay.py  # Recompute Table 4 from 112 Linux logs
python -B reproduce.py --check  # Verify the distributed files
python -B reproduce.py          # Replay the archived evidence offline
```

For a fresh run, see the [Rust tests](hybrid/), [Lean build](formal/README.md#reproduction) and [benchmark instructions](benchmarks/). The offline replay checks existing records.

[Earlier versions](archive/) include the original [Goldilocks crate](archive/goldilocks/) and the [Rev2 manuscripts and reviews](archive/rev2/).
