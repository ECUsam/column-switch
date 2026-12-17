# File and Rust interfaces

Each commitment covers exactly 1,048,576 base-field evaluations. The verifier reads only the public statement and proof. Keep the table on the prover side. Commitments and proofs are deterministic and do not provide zero knowledge.

## Run the sample

Use a fresh output directory. All output paths must be new. These commands run from the repository root with Rust's default target directory.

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

## Reuse setup

When the point is already available, `prove TABLE CM POINT VALUE PROOF` builds the public parameters and first Merkle tree once. It creates CM, VALUE and PROOF. The bytes match separate `commit` and `open` commands for the same inputs. Keep the two steps separate if the verifier must see the commitment before selecting the point.

```sh
./target/release/column-switch prove trial/table trial/cm2 trial/point trial/value2 trial/proof2
./target/release/column-switch verify-many trial/cm trial/point trial/value trial/proof trial/cm2 trial/point trial/value2 trial/proof2
```

`verify-many` takes one or more groups of four paths in CM, POINT, VALUE, PROOF order. It checks each proof independently with a shared profile and seed. It stops at the first error, identifies a rejected proof by its one-based index, and prints a single `ACCEPT` only if every check passes.

Set `COL_TIMING=1` to print `setup_ms` to stderr when parameters are built. Verification also reports `verify_ms` for the first call to the verifier, excluding setup and file I/O. Commands that skip setup, such as `sample`, have no timing output.

## Public setup

```text
column-switch [--profile low512|p79|p78|base|indexed|delta|delta56|delta78] [--seed U64] COMMAND
```

The CLI defaults to `--profile low512 --seed 2600`. Supply options before the command. Match the seed, profile and tree hash on both sides. The verifier should derive its configuration from the agreed public setup. Use `info` to compare configuration IDs out of band. The 64-bit seed supports reproducible research and does not imply a theorem about ideal independent setup randomness.

| CLI | Rust | First samples | First code |
| --- | --- | ---: | --- |
| `low512` | `Profile::Low512` | 79 | Expand-accumulate-accumulate, dimension 512, degree 6, then six paired layers |
| `p79` | `Profile::Main79` | 79 | Dimension-32 product base and paired layers |
| `p78` | `Profile::Short78` | 78 | Same construction as p79 with its own first gate |
| `base` | `Profile::Original82` | 82 | Original paired construction and original gates |
| `indexed` | `Profile::Indexed` | 79 | Indexed EAA with the full final leaf |
| `delta` | `Profile::Delta` | 79 | Same setup as indexed, seven final differences |
| `delta56` | `Profile::Delta56` | 79 | Indexed EAA with 56 draws at the first tail, seven differences |
| `delta78` | `Profile::Delta78` | 78 | Indexed EAA with 78 head draws, seven differences |

The tail counts are 55, 28 and 19 except for `delta56`. The four indexed profiles use `Verifier::new(seed, profile)` automatically for both verification commands. The `info` command reports fully expanded prover arrays. The indexed verifier retains 748,288 bytes of code arrays. The full and short encodings in `indexed` and `delta` have the same identifier and commitment. The outer profile selects exactly one parser. Never infer the codec from an identifier or retry after rejection. `CS_MERKLE=fast` enables tiled tree construction, and `CS_MERKLE=base` restores the default level order. The default CLI uses SHA-256 and rejects other `COL_HASH` settings. Set `COL_THREADS` between 1 and 64 before starting a process to control parallel construction. The default is one. The profile and seed are explicit options independent of benchmark overrides such as `CS_BASE` and `COL_PROFILE`.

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
