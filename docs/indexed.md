# Choosing a verifier and a wire format

The largest improvement for a first check comes from drawing only the requested parts of the public code. For repeated checks at one seed the full expansion can pay for itself. A separate choice is whether to spend more verifier time restoring the final columns to save at most 456 bytes per proof.

## Measurements

These are medians in milliseconds for 20 seeds, 2600 through 2619. The table is $X[i]=i$, and all 20 coordinates are 7. We used release builds on Windows x64 with Rust 1.99.0, thin LTO, runtime SHA-256 acceleration and eight workers. Cases rotate within each seed. The CLI, full verifier and lean verifier accepted the same statements and proofs. No file cache was flushed. Use comparisons within this run. The older paper and software SHA measurements are separate experiments.

| Profile | Full setup | Tree construction | Commit + open | Excluding work search | Full warm check | Lean warm check |
|---|---:|---:|---:|---:|---:|---:|
| Low512, level order | 78.23 | 40.86 | 252.72 | 238.43 | 1.55 | — |
| Low512, tiled | 80.10 | 29.24 | 246.82 | 231.52 | 1.56 | — |
| Indexed | 27.86 | 27.82 | 242.59 | 220.93 | 1.57 | 1.76 |
| Delta | 27.36 | 28.71 | 240.34 | 227.69 | 1.82 | 2.21 |
| Delta56 | 27.20 | 28.20 | 235.72 | 219.65 | 1.85 | 2.22 |
| Delta78 | 27.72 | 29.64 | 240.30 | 220.43 | 1.87 | 2.20 |

The core timer excludes setup and calculation of the external claim. Warm times take the median of 21 checks per process and then the median across processes. Every timed check is verified. The separate direct verifier also checks each full-parameter proof. Work search varies with each descriptor and seed. The observed medians do not establish a speed ordering for close results.

| Verification in a fresh process | Parameter generation | First check | Sum per run | Entire process | Code arrays |
|---|---:|---:|---:|---:|---:|
| Low512 | 73.67 | 2.18 | 75.80 | 111.58 | 25,422,592 B |
| Indexed | 3.00 | 2.61 | 5.58 | 38.78 | 748,288 B |
| Delta | 2.99 | 2.95 | 5.89 | 38.74 | 748,288 B |
| Delta56 | 2.97 | 2.92 | 5.89 | 39.13 | 748,288 B |
| Delta78 | 2.90 | 2.90 | 5.68 | 38.40 | 748,288 B |

The sum column takes a median after adding both timings for each seed. The entire process includes launch, input, output and exit. The CLI uses tiled proving in all five cases. The array counts exclude stack, code, metadata, temporary buffers and allocator overhead. No embedded tables are used.

For $m$ verifications at a fixed setup, estimate the time in each core run as setup plus first check plus $(m-1)$ warm checks. The median paired difference first favors expanded arrays at about 150 checks for Indexed, 99 for Delta, 95 for Delta56 and 75 for Delta78. These are extrapolations for repeated checks of one statement. They omit file access and memory pressure. Keep the expanded `Pcs` when it is already available from proving. For occasional verification use `Verifier::new(seed, profile)`.

## What changed

* **Random access.** The header, keyed 21-element pages and individual tail rows define a new setup version. The verifier retains the common EAA and tail slopes. The prover builds the same virtual arrays in parallel. Rejection sampling resumes inside the selected stream. There is no input parameter cache. Indexed commitments are incompatible with sequential Low512.
* **Merkle construction.** `CS_MERKLE=fast` builds aligned 1024-leaf subtrees. Every address, domain, sibling order and digest is preserved. Level order remains the default. In the matched Low512 comparison all 20 proof digests matched the historical replay and the tiled run. The paired median tree saving was 11.09 ms with 20 wins. The paired median saving in commit plus open was 7.09 ms with 15 wins. A tree timer measures all four trees. Emitting their authentication strings took about 0.3 ms.
* **Authentication.** Delta sends seven differences in the final leaf and recovers the missing component from the disclosed 64 values. This changes no sibling hash. The full verifier's profiled authentication interval rose from 0.296 to 0.574 ms, including reconstruction. Indexed and Delta had identical commitments and all four work challenges and nonces in 20 pairs. Each of these particular pairs saved 456 bytes. With repeated queries the saving is 24 bytes per distinct last leaf. [The reduction](indexed-security.md) uses the full reconstructed bytes before the last batch. [The tree bound](tree-bound.md) explains why tree arity alone cannot reduce expected sibling count in this model.

## Operating points

| Profile | Draws | Mean KiB | Probability above 96 KiB | Expected trials | Fits observed |
|---|---|---:|---:|---:|---:|
| Indexed | 79/55/28/19 | 95.8573 | 41.393% | 615,223 | 12/20 |
| Delta | 79/55/28/19 | 95.4125 | 13.010% | 615,223 | 17/20 |
| Delta56 | 79/56/28/19 | 95.8146 | 36.639% | 391,768 | 13/20 |
| Delta78 | 78/55/28/19 | 94.8696 | 1.181% | 988,047 | 20/20 |

Size includes the 56-byte commitment. Expected trials are logical serial searches. The distributions assume independent uniform draws with replacement and no retries for a favorable size. The exact integer enumeration fixes the code lengths, four gates, list thresholds, 0.874 work allocation, at least 28 draws at each of the first three gates and a minimum threshold of $2^{44}$. It finds 37 feasible schedules under the mean size constraint and nine nondominated points in mean size and expected trials. Delta56 minimizes expected trials under the mean constraint. Delta78 does so under a 5% overflow limit. Even the smallest feasible worst case in the family is 101,432 bytes. None gives a hard 96 KiB limit.

## Reproduction

Use Python 3.10 or later without optimization. From the project root, set the Cargo release LTO override to `thin` and leave `RUSTFLAGS` unset. The measurements use the default dependency features.

```powershell
$env:CARGO_PROFILE_RELEASE_LTO = 'thin'
cargo build --release --locked
cargo test --release --locked
python -B certificates/indexed.py
python -B certificates/compact_wire.py
python -B scripts/indexed_bench.py --out trial/indexed --runs 20 --reps 21 --seed 2600
python -B scripts/indexed_bench.py --out experiments/indexed --summarize
```

The last command checks archived rows, recomputes work digests, compares CLI and core proof digests and regenerates the two median tables. The [core runs](../experiments/indexed/core.csv), [fresh processes](../experiments/indexed/cli.csv) and [schedule enumeration](../experiments/indexed/schedules.csv) include all cases. In the core table a zero in a legacy lean column means unavailable. The archival benchmark case name p79 denotes the base override. The actual schedule and codec appear separately.

For a single short proof with the minimum expected work under a mean budget, use new paths and agree on the profile before setup.

```powershell
$env:COL_THREADS = '8'
$env:CS_MERKLE = 'fast'
$exe = '.\target\release\column-switch.exe'
& $exe sample table point
& $exe --profile delta56 --seed 2600 prove table cm point value proof
& $exe --profile delta56 --seed 2600 verify cm point value proof
```

The probability bound is per preselected profile under the paper's classical ideal permutation and random oracle experiment. It includes the probability of a bad random code. The integer checks verify finite bounds under the mathematical lemmas. No production security audit, proof for concrete hash implementations, hiding claim or joint guarantee under adaptive profile selection is implied.
