# File and Rust interfaces

The CLI operates on a single commitment to a table of exactly 1,048,576 base-field evaluations. Its verifier reads the public statement and proof in a separate process. Keep the table on the prover side. Commitments and proofs are deterministic and do not provide zero knowledge.

## Run the sample

Use a fresh output directory. All output paths must be new, including both files written by `sample` or `open`. These commands run from `archive/goldilocks` with Rust's default target directory.

```sh
cargo build --release --locked --bin column-switch
mkdir trial
./target/release/column-switch info
./target/release/column-switch sample trial/table trial/point
./target/release/column-switch commit trial/table trial/cm
./target/release/column-switch open trial/table trial/cm trial/point trial/value trial/proof
./target/release/column-switch verify trial/cm trial/point trial/value trial/proof
```

The first two numeric inputs are the same as in the benchmark. Entry `i` of the table is `i` and every coordinate of the point is 7. Its multilinear extension is the weighted sum of the bits, so the value is `[7340025, 0, 0]`. With default options the proof has 98,192 bytes. SHA-256 of the concatenation `cm || proof` is `3610fe732cfedaf62735fca3538e8ecbab72653dfb4fe0bd5afde11aa1c30cea`. This length applies to this example only. Merkle paths are shared.

## Public setup

```text
column-switch [--profile low512|p79|p78|base] [--seed U64] COMMAND
```

The CLI defaults to `--profile low512 --seed 2600`. Supply options before the command. Match the seed, profile and tree hash on both sides. The verifier should derive its configuration from the agreed public setup. Use `info` to compare configuration IDs out of band. The 64-bit seed supports reproducible research and does not imply a theorem about ideal independent setup randomness.

| CLI | Rust | First samples | First code |
| --- | --- | ---: | --- |
| `low512` | `Profile::Low512` | 79 | Expand-accumulate-accumulate, dimension 512, degree 6, then six paired layers |
| `p79` | `Profile::Main79` | 79 | Dimension-32 product base and paired layers |
| `p78` | `Profile::Short78` | 78 | Same construction as p79 with its own first gate |
| `base` | `Profile::Original82` | 82 | Original paired construction and original gates |

All profiles use the same 55, 28 and 19 tail sample counts. The default CLI uses SHA-256 and rejects other `COL_HASH` settings. Set `COL_THREADS` between 1 and 64 before starting a process to control parallel construction. The default is one. The profile and seed are explicit options independent of benchmark overrides such as `CS_BASE` and `COL_PROFILE`.

## Input and output formats

All fields use canonical little-endian unsigned 64-bit coefficients less than 18,446,744,069,414,584,321. An extension scalar stores three such coefficients in the order `[a, b, c]`, denoting `a + b*u + c*u^2` with `u^3 = 2`. Files have no headers, lengths, padding or separators.

| File | Bytes | Encoding |
| --- | ---: | --- |
| TABLE | 8,388,608 | Base elements in increasing index order, coordinate zero is the most significant bit. |
| POINT | 480 | Twenty extension scalars in coordinate order. |
| CM | 56 | 32-byte Merkle root followed by one extension scalar for the anchor value. |
| VALUE | 24 | One extension scalar, the public evaluation claim. |
| PROOF | Variable | Raw Simple 4/2/2 bytes. The decoder consumes the whole file. |

For application data, supply your own TABLE and POINT files instead of running `sample`. The point can be chosen after commitment. The CLI's `open` recomputes the commitment and checks it against CM before producing VALUE and PROOF. To verify an externally expected claim, provide that claim as VALUE or check it independently. Trusting a prover's choice of commitment, point and value would establish only their consistency.

A successful operation exits with code 0. The verifier prints `ACCEPT` on success and `REJECT` with exit code 1 for a rejected proof. Argument, encoding, file and recommitment errors exit with code 2. Treat any nonzero exit as failure.

## Rust library

For several openings of the same table, keep the returned `Committed` object. This avoids rebuilding the first Merkle tree for each point. The original `Pcs::new(seed)` retains the `base` profile. Use an explicit profile to reproduce the file CLI.

```rust
use column_switch::{Pcs, Profile, DIM, LEN};

let pcs = Pcs::with_profile(2600, Profile::Low512);
let values = (0..LEN as u64).collect::<Vec<_>>();
let state = pcs.commit(&values).unwrap();
let cm = state.commitment();
let point = [[7, 0, 0]; DIM];
let (value, proof) = state.open(&point).unwrap();
assert_eq!(value, [7340025, 0, 0]);
assert!(pcs.verify(&cm, &point, value, &proof));
```

Run `cargo run --locked --release --example minimal` for two openings of a single original-profile commitment. The integration tests in `tests/cli.rs` and `tests/profiles.rs` check the sample digest, archived vectors and a genuinely extension-valued evaluation.
