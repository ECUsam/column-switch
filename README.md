# Column Switch · Simple 4/2/2

[Read the paper](paper/Column_Switch.pdf) · [Command line and Rust API](docs/cli.md) · [Measurements](experiments/README.md) · [Numerical checks](certificates/README.md)

[Indexed setup and final-column compression](docs/indexed.md) compares verifier latency, tree construction, communication and expected work. The [security note](docs/indexed-security.md) and Appendix A cover on-demand setup and seven-difference decoding. The [earlier full-column study](docs/frontier.md) uses sequential parameters. Use `--features embed-params` to compile the public Low512 tables for seed 2600 into the verifier. The default build still expands the supplied seed at run time.

A private research implementation of multilinear commitments for a table of 1,048,576 Goldilocks elements. The verifier checks a 20-coordinate evaluation in a cubic extension without reading the input table. The commitment is 56 bytes.

The prover hashes complete columns of a 32-row encoding. A single anchor and 62 differences reduce the opening to one inner product. Each switch commits eight shorter rows before querying the old table. One early cubic coefficient plus three more coefficients complete the first round. The next two rounds send two coefficients each. After three switches the prover discloses 64 entries and performs six final quadratic rounds.

## Quick start

Use a recent stable 64-bit Rust toolchain. The tested toolchain was Rust 1.99.0 on Windows x64. Run the commands from the checkout root with a fresh `trial` directory. The verifier can run in another process with only the four public files.

```sh
cargo test --release --locked
cargo build --release --locked
mkdir trial
./target/release/column-switch sample trial/table trial/point
./target/release/column-switch commit trial/table trial/cm
./target/release/column-switch open trial/table trial/cm trial/point trial/value trial/proof
./target/release/column-switch verify trial/cm trial/point trial/value trial/proof
```

The example returns `[7340025, 0, 0]` and `ACCEPT`. The CLI uses SHA-256 and defaults to `--profile low512 --seed 2600`. The sample opening is 98,192 bytes. Run `cargo run --release --locked --example minimal` to reuse one commitment twice. The file CLI recomputes the commitment during opening. Benchmarks retain it in memory.

## Profiles

| CLI | Rust profile | First encoder | Draws | Expected commitment + proof |
| --- | --- | --- | --- | ---: |
| `base` | Original82 | 32, ten paired layers | 82/55/28/19 | 97.482 KiB |
| `p79` | Main79 | 32, ten paired layers | 79/55/28/19 | 95.857 KiB |
| `p78` | Short78 | 32, ten paired layers | 78/55/28/19 | 95.314 KiB |
| `low512` | Low512 | 512, degree-six EAA and six paired layers | 79/55/28/19 | 95.857 KiB |
| `indexed` | Indexed | Indexed EAA, full leaf | 79/55/28/19 | 95.857 KiB |
| `delta` | Delta | Indexed EAA, seven differences | 79/55/28/19 | 95.412 KiB |
| `delta56` | Delta56 | Indexed EAA, seven differences | 79/56/28/19 | 95.815 KiB |
| `delta78` | Delta78 | Indexed EAA, seven differences | 78/55/28/19 | 94.870 KiB |

For fresh verifiers use `Verifier::new(seed, Profile::Indexed)`. Use `Profile::Delta56` when minimizing expected work under a 96 KiB mean budget, or `Profile::Delta78` for the lowest expected work under a 5% overflow constraint. For all three, set `CS_MERKLE=fast` on the prover to use aligned subtrees. Indexed profiles use SHA-256. Keep the outer profile and seed fixed before oracle access. A changed setup requires a new commitment.

The reference profile in the paper is Main79. Low512 uses the optimized first encoder. The current implementation delays modular reduction in the tails for all profiles. For compatibility, `Pcs::new(seed)` keeps Original82. Use `Pcs::with_profile(seed, Profile::Low512)` to match the CLI. Set `COL_THREADS=8` before starting a process to use the measured worker count. The runtime default is one.

## Reproduce the paper

```sh
python -B certificates/check.py
python -B experiments/check.py
cargo build --release --locked --features sha2/force-soft
python -B experiments/rerun.py --batch tail --count 24
```

Python 3.10 or later suffices. The 24-seed replay in [replay.csv](experiments/replay.csv) gave a median 379.66 ms for commitment plus opening, 2.672 ms for verification and 95.945 KiB combined. These times exclude setup and external value calculation. Only 14 of 24 proofs with commitments fit in 96 KiB. The [historical dataset](experiments/observations.csv) includes separate WHIR runs. The replay checks Simple alone.

Build the [LaTeX source](paper/Column_Switch.tex) with two runs of `pdflatex -halt-on-error Column_Switch.tex` in `paper/`. The bibliography is included. No external figures or shell escape are required.

## Scope

The fixed-profile extraction theorem is for Main79, Short78 or Low512 chosen before oracle access, in a classical ideal-permutation and random-oracle model. Appendix A treats the indexed profiles separately. Its extractor uses an ordered oracle log after an accepted opening. The Rust API implements honest commitment, opening and public verification. The numerical scripts check inequalities assuming the proof lemmas. The benchmark seed is public. This implementation has no hiding, production audit, guarantee for adaptively selected configurations or concrete-hash security proof.

The benchmark binary retains older experimental modes for comparisons. Only the eight profiles in the table are exposed by the file interface. Publication to crates.io is disabled.
