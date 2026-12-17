# Cold verification and the 96 KiB frontier

See the [indexed setup study](indexed.md) for the newer profiles and reproduction commands. The results below concern the earlier full-column format.

For one opening and a small number of verifications, use Low512 with 79/55/28/19 draws. If 96 KiB is a hard limit, every schedule studied here can exceed it. With that limit on the mean, 79/55/28/19 minimizes the expected number of work trials within the family below.

## The measured choices

Each row uses 24 seeds from 2600 through 2623 on the same table and point as the manuscript. Order rotates in blocks of eight, with one process per configuration and seed. The prover uses eight threads. Verification is the average of 30 timed calls per process after an untimed-for-this-average first check. Values below are medians across processes. P includes work search and excludes setup and external evaluation. These timings use software SHA-256, the delayed reduction kernel and native CPU code generation on Windows x64.

| Profile | P (ms) | V (ms) | Expected KiB | At most 96 KiB in the model |
|---|---:|---:|---:|---:|
| Low512 | 252.18 | 1.325 | 95.857 | 58.607% |
| Main79 | 272.74 | 1.222 | 95.857 | 58.607% |
| Short78 | 277.24 | 1.202 | 95.314 | 89.961% |
| Original82 | 286.61 | 1.230 | 97.482 | 0.550% |

The first three rows are nondominated for these three costs. The small difference between Main79 and Short78 verification is noisy. For each seed one can charge the prover plus m warm verifications, then take the median across seeds. At m = 100 the median is 384 ms for Low512 and 400 ms for Short78. At m = 500 the corresponding numbers are 913 and 885 ms. This counts aggregate time, not parallel latency. A separate native SHA-256 dispatch run was much more variable. Compare builds within a run. All 96 pairs gave identical transcript hashes, lengths and logical work counts. All 24 Low512 digests also match the manuscript replay.

## What the size budget buys

Fix the four code lengths, list thresholds, leaf widths, 4/2/2 interaction, the 0.874 work allocation, at least 28 draws on each of the first three tables and at least 2^44 for each 64-bit work threshold. For each draw vector the largest admissible integer gate threshold minimizes the expected number of work trials. The coordinatewise minimum is (78,55,28,18). A new draw either duplicates a leaf or replaces an unopened subtree digest with at least a leaf, so the size is nondecreasing for every fixed prefix of draws. The rational checker stops increasing each coordinate once its mean alone with all others minimal exceeds the budget. It finds 14 feasible vectors, six of which are nondominated in expected bytes and expected work trials. See [the complete frontier](../experiments/schedules.csv).

| Draws | Expected KiB | Mean work trials | Chance of fitting 96 KiB | Worst bytes |
|---|---:|---:|---:|---:|
| 79/55/28/19 | 95.857 | 615,223 | 58.607% | 102,856 |
| 78/56/28/19 | 95.717 | 764,591 | 68.594% | 102,728 |
| 78/55/28/19 | 95.314 | 988,047 | 89.961% | 102,280 |
| 78/55/28/18 | 94.925 | 2,013,676 | 98.207% | 101,864 |

The budget is 98,304 bytes, counting the 56-byte commitment and excluding the statement. The bottom row is the only choice with at least 95% fit probability under these constraints. Increasing any one of its four coordinates gives at most 89.961%. It is also the smallest possible worst case. Even that maximum exceeds the budget. The two schedules with modified tails are numerical candidates only. The implementation and paper retain their original schedules. Expected work is independent of the machine and should not be interpreted as a proof time.

For a tree of height d and s independent draws, split the draws between the children with Binomial(s, 1/2). Each empty child of an occupied node costs one 32-byte digest. An occupied leaf costs 8 units for the head and 6 for a tail, irrespective of multiplicity. Convolve the two child distributions for each split, mix by the binomial probabilities, then convolve all four trees. Add 4,072 fixed bytes. The integer implementation rounds each probability down on a 2^-42 grid and charges all missing mass to the upper bound. Its overflow intervals have width below 4.3e-10. A separate floating-point Rust implementation computes quantiles and maxima. Both use the independent uniform model with replacement. No retries or changes to verification are used to meet a size target.

## Fresh processes

The three tail mixes contain 1,884,160 index-weight pairs. Verification accesses at most 3,314. The setup tape is sequential. The fixed build samples the same arrays once during compilation and borrows aligned immutable slices from the executable. The OS can page them in as needed. An exact setup descriptor match selects this path. Different seeds, profiles or tree hashes fall back to the ordinary sampler. The runtime sampler reads groups of words, and power-of-two index bounds use a mask. The tests compare compiled tables with the original scalar tape including every coefficient, index, slope and EAA array. No caller-provided cache is parsed.

| Median of 24 processes | Seed expansion | Embedded tables |
|---|---:|---:|
| Setup, one verification | 31.942 ms | 0.041 ms |
| First verification computation | 1.862 ms | 2.429 ms |
| One complete CLI invocation | 50.000 ms | 17.868 ms |
| 16 checks in one invocation | 80.418 ms | 47.251 ms |
| Executable | 1,757,184 B | 27,180,032 B |

Each mode verified the same Low512 seed-2600 sample, with no witness available. Each process has a fresh address space. OS file caches were not flushed. Wall time includes process launch, file reads, setup, verification, diagnostic output and exit. The first read of embedded pages moves part of setup into the first check. The 16-check measurement repeats the same statement to isolate amortization. In a service, keep one Pcs and reuse it. A fixed public seed here is a reproducible benchmark setting, with the same security limitations as the original paper.

## Reproduction

Use the published Rust toolchain and set RUSTFLAGS to `-C target-cpu=native` for both builds. The commands below use PowerShell. The fixed build uses seed 2600 unless CS_EMBED_SEED is set when compiling. The runtime seed must match it to use the fast path.

```powershell
$env:RUSTFLAGS = "-C target-cpu=native"
cargo build --locked --release --features sha2/force-soft
Copy-Item -LiteralPath target/release/column-switch.exe -Destination target/live.exe
cargo build --locked --release --features embed-params,sha2/force-soft --bin column-switch
python -B experiments/startup.py --live target/live.exe --fixed target/release/column-switch.exe > startup-local.csv
python -B experiments/startup.py --summary startup-local.csv
python -B experiments/frontier.py > comparison-local.csv
python -B experiments/frontier.py --summary comparison-local.csv
python -B certificates/check.py
python -B certificates/schedules.py
python -B certificates/wire_bounds.py
cargo run --locked --release --example wire
cargo test --locked --release --features embed-params,sha2/force-soft
```

The benchmark executable always uses seed expansion. The CLI and library can use embedded parameters. The software runs are [frontier_soft.csv](../experiments/frontier_soft.csv) and [startup_soft.csv](../experiments/startup_soft.csv). The native dispatch comparisons are [frontier.csv](../experiments/frontier.csv) and [startup.csv](../experiments/startup.csv). The native schedule sweep was run on the original kernel before the sampler change. The software sweep uses the updated sampler. The standalone startup comparisons use the updated sampler for both hash builds.
