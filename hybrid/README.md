# Hybrid on BabyBear and KoalaBear

> **AI generated all original content.** Humans only set the research direction. [AI use disclosure, p. 21](../paper/Column_Switch_Hybrid_Rev3_Main.pdf#page=21)

[Protocol](wide/src/protocol.rs) · [Prover and verifier](wide/src/engine.rs) · [Framing test](wide/tests/hybrid_framing.rs) · [Paper](../paper/) · [Benchmarks](../benchmarks/)

The [Rust crate](wide/) implements the packed, three-table Hybrid profile from Theorem 5.2. It uses two anchors, a Reed–Solomon head of rate 1/4 and two mixed tails. The same driver also runs timing controls. Pass `hybrid` explicitly to select the profile in the paper.

## Test both fields

Run from the repository root with stable Rust. The default field is KoalaBear. The `baby` feature selects BabyBear.

```sh
cargo test --release --locked --manifest-path hybrid/wide/Cargo.toml --tests
cargo test --release --locked --manifest-path hybrid/wide/Cargo.toml --tests --features baby
```

## Run one example

The arguments select the profile, workload seed, number of verification repetitions and input distribution.

```sh
cargo run --release --locked --manifest-path hybrid/wide/Cargo.toml -- hybrid 51400 21 random
```

Add `--features baby` before the argument separator to run BabyBear. The measured prover releases its witness after a successful opening. The theorem allows repeated openings of the same commitment. For the paper's eight-worker setup and paired inputs, see the [Linux data guide](../benchmarks/).

The [tests](wide/tests/) check arithmetic, openings and an honest transcript. The [Lean guide](../formal/) states the assumptions behind extraction. The [rational certificate](checks/hybrid_security.py) checks the Hybrid parameters for both fields. Run it with `python -I -B hybrid/checks/hybrid_security.py` from the repository root.
