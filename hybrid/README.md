# Column Switch · Hybrid Rev2

This directory holds the paper, the [dual-anchor Rust implementation](wide/) and the archived releases. The [repository overview](../README.md) introduces the construction and its comparison with Plonky3 WHIR.

## Paper and reproduction

[Main paper](Column_Switch_Hybrid_Rev2_Main.pdf) · [Full paper](Column_Switch_Hybrid_Rev2.pdf) · [Appendices](Column_Switch_Appendices.pdf) · [Appendix D.3](Column_Switch_Appendix_D3.pdf)

[LaTeX sources and build instructions](../manuscript/) · [Replay Table 4](../benchmarks/) · [Lean theorem guide](../formal/)

[Rev2 v8](Column_Switch_Hybrid_Rev2.zip) contains the LaTeX sources, algorithm implementations, recorded measurements, proof evidence and numerical checks. Extract it to an empty directory and run `python -B verify_release.py` there with Python 3.12. The script checks archived evidence and replays calculations. Compiling Lean and testing Rust are separate steps.

## Rust

From this directory, run both fields with the locked dependencies.

    cargo test --release --locked --manifest-path wide/Cargo.toml --tests
    cargo test --release --locked --manifest-path wide/Cargo.toml --tests --features baby

The default is KoalaBear. The baby feature selects BabyBear. The source under wide matches rs_mother/wide in v8 after LF normalization. [Rust workspace](Column_Switch_Rust_Worktree.zip) preserves the development checkout including Indexed, tests and experiments, without Git metadata or build outputs.

## Benchmark data and formal evidence

- [Linux trials](Tokyo.zip) and [Figure 6 data](linux_frontier.csv) accompany the [two-field plot](Column_Switch_Linux_Pareto.png). The main and supplementary trials have separate baselines.
- [Lean V17](CST2_Lean_V17.zip) is frozen. See the [scope notes](CST2_Lean_V17.md) and Table 3. Lemmas D.3 and D.4 give handwritten arguments for the ideal execution laws.

## Review history

Both reviews used the [v6 archive](Column_Switch_Hybrid_Rev2_v6.zip). Keep it separate from v8. When replaying the reviews, use the original filename Column_Switch_Hybrid_Rev2.zip in a separate directory.

- [Security review](Column_Switch_Security_Review.pdf) and [checks](Column_Switch_Security_Review.zip)
- [Second proof review](Column_Switch_Proof_Review_II.pdf) and [checks](Column_Switch_Proof_Review_II.zip)

Run `sha256sum -c SHA256SUMS` here to check the 42 released files against the [manifest](SHA256SUMS).
