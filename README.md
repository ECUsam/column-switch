# Column Switch

**Multilinear Commitments from Exact Agreement Supports**

[Main paper · 22 pages](hybrid/Column_Switch_Hybrid_Rev2_Main.pdf) · [Full paper · 95 pages](hybrid/Column_Switch_Hybrid_Rev2.pdf) · [LaTeX](manuscript/) · [Rust](hybrid/wide/) · [Lean 4](formal/) · [Experiments](benchmarks/)

A prover encodes an entire table, yet opens only a few columns. A high-rate code saves work on the first operation but can make the second expensive. **Can the prover change codes as the message shrinks?**

Column Switch lets successive tables use different linear codes. Our three-table construction, **Hybrid**, uses a rate-1/4 Reed–Solomon head where encoding dominates. The two smaller tables use sparse mixtures of Reed–Solomon rows. More redundancy there saves queries and leaves more of the proof budget for the first table.

## How a switch preserves the claim

**Which columns agree?** A random projection can hide inconsistencies. We weight each exact agreement set by the probability of hiding its residual space. This lifts scalar list bounds to matrix claims on the same columns. Two independently sampled anchors let the Hybrid extractor use this bound without enumerating the list (§4.1).

**When is a candidate fixed?** The prover sends the cubic coefficient of a quartic before the verifier samples columns. Sampling changes the equation but leaves that coefficient intact. Theorem 4.4 proves that degree four is minimal for a separating invariant linear readout in the affine-fold model of §4.2.

[**Theorem 5.2**](formal/REVIEW.md) gives a deterministic straight-line extractor without a general proximity-gap assumption. Fix Hybrid on BabyBear or KoalaBear and the public seed before oracle access. In the classical model with a shared ideal compression function and an independent ideal permutation, the extraction error is below $0.843751\,t/2^{128}$ for $1 \le t \le 2^{128}$. The work budget includes setup and verification.

## Hybrid and Plonky3 WHIR

Table 4 compares Hybrid with WHIR-J8, the fastest Johnson schedule we tested below 100 KiB. Both use SHA-256 on eight Linux workers with $2^{20}$ field elements. Each row reports medians over 28 runs. Proving includes commitment, opening and work search, with setup measured separately. Size includes the commitment.

| Field | Scheme | Prove (ms) | Verify (ms) | Size (KiB) | Peak RSS (MiB) |
|---|---|---:|---:|---:|---:|
| BabyBear | **Hybrid** | **14.26** | 0.675 | 96.60 | **49.9** |
| BabyBear | WHIR-J8 | 85.02 | **0.461** | 95.80 | 250.5 |
| KoalaBear | **Hybrid** | **14.15** | 0.659 | 96.46 | **49.9** |
| KoalaBear | WHIR-J8 | 85.38 | **0.450** | 96.08 | 250.5 |

The median paired proving speedups were **5.96×** on BabyBear and **6.04×** on KoalaBear. Including setup once per opening reduces these ratios to 4.25× and 4.32×. Hybrid used about one fifth of the peak memory. Verification took about 0.21 ms longer.

[![Proving time against proof size for BabyBear and KoalaBear, with separate panels for the main and supplementary trials](hybrid/Column_Switch_Linux_Pareto.png)](hybrid/Column_Switch_Linux_Pareto.png)

*Figure 6.* Lower points prove faster. Points farther left send fewer bytes. In the separate trial in panel (b), Hybrid proved about 1.9× as fast as WHIR-C2, which assumes a capacity conjecture. C2 sent fewer bytes and verified faster. P2 marks Poseidon2. See the [data guide](benchmarks/) for the controls and trial design.

## Reproduction

Run from the repository root with Python 3.12 and stable Rust.

```sh
# Recompute Table 4 from the recorded Linux runs
python -B benchmarks/replay.py

# Test Hybrid on KoalaBear, then BabyBear
cargo test --release --locked --manifest-path hybrid/wide/Cargo.toml --tests
cargo test --release --locked --manifest-path hybrid/wide/Cargo.toml --tests --features baby

# Verify the release hashes and replay the archived checks offline
python -B reproduce.py
```

The offline replay checks saved measurements, numerical certificates and stored Lean evidence. Use [the manuscript guide](manuscript/) to build the PDF and [the formalization guide](formal/) to compile the proofs. The [release index](hybrid/) links the original archives and the two reviews of v6.

## Proof coverage

[Review Theorem 5.2 in Lean](formal/REVIEW.md) · [中文审阅指南](formal/REVIEW.zh-CN.md) · [Browse the frozen sources](formal/v17/)

The guide traces acceptance, uniqueness and evaluation through the frozen development of 722 modules and 3,285 named results. Table 3 separates the checked results from their execution assumptions. [Appendix D.3](hybrid/Column_Switch_Appendix_D3.pdf) gives the handwritten arguments for `Source` and `Matches`. The [Rust replay test](hybrid/wide/tests/hybrid_framing.rs) checks the bytes of an honest proof. The Rust parser and concrete hash functions remain outside the formal guarantee.

## Earlier implementation

The root Cargo package, `src/`, `experiments/` and `paper/` preserve the earlier Goldilocks study. See the [Simple 4/2/2 guide](docs/goldilocks.md) for its CLI, parameters and historical measurements.
