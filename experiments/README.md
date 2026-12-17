# Reproducing the measurements

See the [indexed setup study](../docs/indexed.md) for the newer profiles and reproduction commands. The results below concern the earlier full-column format.

Run these commands from the repository root with Python 3.10 or newer. The analysis uses only the standard library.

```sh
python -B experiments/check.py
cargo build --locked --release --bin column-bench --features sha2/force-soft
python -B experiments/rerun.py
```

The first command checks the archived data and prints the medians, paired ratios and ideal wire expectations. The last command runs one delayed-reduction case at seed 2600 and prints fresh CSV to standard output after checking the result against the archive. A nonzero exit code means the run failed or a deterministic field disagreed. For all recorded Simple seeds, use the commands below.

```sh
python -B experiments/rerun.py --batch legacy --count 6
python -B experiments/rerun.py --batch release --count 6
python -B experiments/rerun.py --batch check96 --count 20
python -B experiments/rerun.py --batch tail --count 24
```

Use `--exe` to select a different build, `--start` for the first seed, and `--reps 2` for a quick functional check. The historical measurements use 100 verifications per process. The driver uses the current Rust kernel throughout. It checks the configuration digest when available, SHA-256 of the commitment followed by the proof, all four gate challenges and nonces, trial count and wire length. It skips the superseded arithmetic kernel and external WHIR program. This replays Simple transcripts. Timing, process order and peak memory depend on the host and build.

The separate [replay.csv](replay.csv) records 24 new processes running low512 with delayed reduction. The checker compares its configuration IDs, byte counts, trial counts and proof hashes against the archive. Use a different file for new runs.

## Historical observations

Each row of [observations.csv](observations.csv) comes from one process log. All runs use the table of integers 0 through 1,048,575 and the 20-coordinate point with every entry equal to 7. Its multilinear extension evaluates to 7,340,025. A seed selects public benchmark randomness, so the seed count does not measure input diversity.

| Batch | Seeds | Prover threads | Included measurements |
| --- | --- | ---: | --- |
| legacy | 2410–2415 | 1 | Original82 from the earlier single-thread test |
| release | 2410–2415 | 8 | Original82, Main79 and Short78 |
| check96 | 2500–2519 | 8 | Dense Main79, low512 and all three WHIR settings |
| tail | 2600–2623 | 8 | Original and delayed low512 arithmetic, plus WHIR jb96 |

The legacy and release Original82 rows use the same six transcripts. The check96 batch rotated five programs in forward and reverse order so each occupied each position four times. The tail batch used all six orders of three programs four times each. Within a batch only one program ran at once. The two low512 kernels in the tail batch matched on all 24 configuration and proof digests. Compare paired ratios within a batch. Absolute times changed appreciably between batches.

The historical machine used an Intel Core Ultra 5 125H, Windows x64, Rust 1.99.0 MSVC, release builds, `RUSTFLAGS=-C target-cpu=native` and software SHA-256. CPU affinity and frequency were uncontrolled. For matching native code generation, set that environment variable before building. The portable build command above leaves the target CPU at the Rust default.

## Profiles and accounting

The labels `base`, `p79` and `p78` select 82, 79 and 78 first-table draws, respectively, with a dense base code. The labels `low512`, `orig` and `delayed` use Main79 with a 512-dimensional expand–accumulate–accumulate base, degree six and six upper layers. The last label uses delayed modular reduction. The benchmark command for every Simple measurement is

```text
column-bench reuse 4 1 SEED 100 r32p compact 1 20 sc
```

The driver sets `COL_PROFILE`, `COL_HASH=sha256`, `COL_HEAD_D=0`, `COL_SPLIT=4`, `COL_DIGEST=1`, `COL_FULL_PROBE=0` and the worker count. Low512 also sets `CS_BASE=512` and `CS_DEG=6`.

- Total time is commitment plus opening. It excludes setup, input initialization and external evaluation. Net time subtracts the four measured searches within each process. Each printed column uses its own median. The paired ratios divide times at the same seed before taking a median.
- Verification is the mean of 100 full checks in a process. Simple times the initial check separately. WHIR includes it. The verifier stage timers come from separate profiled checks. They need not add up to the uninstrumented time.
- `head_ms` and `tail_encode_ms` cover first-table encoding and the sum of three later encodings. `tail_mix_pack_ms` sums the corresponding three mixing and packing timers. `peak_bytes` records the observed peak Windows working set. `parameter_bytes` counts expanded arrays. Blank cells mean the log omitted a field.
- `wire_bytes` counts commitment plus proof for Simple and the benchmark argument plus hints for WHIR. The fixed parts are 4,072 and 4,264 bytes respectively. Each adds `auth_or_hint_bytes`. A 96 KiB budget means 98,304 bytes. Expected size can be below this level even when individual proofs exceed it.
- At depth j with s uniform draws with replacement, the expected number of occupied nodes is A(j) = 2^j (1 − (1 − 2^(−j))^s). Authentication costs 32 times the sum of 2 A(j−1) − A(j) over non-root depths. The Simple encoding sends distinct opened leaves. The measured WHIR format charges payload per draw. The checker evaluates these expectations with exact fractions.
- `challenges` and `nonces` contain four space-separated entries in transcript order. The checker recomputes the final SHA-256 digest at each recorded nonce and checks the little-endian threshold and the sum of nonce values plus four. It does not enumerate smaller nonces. Trial counts describe logical search indices, which can differ from hashes performed by parallel workers.

## External comparison

The historical comparator derives from [worldfnd/whir at 60dc2ad5](https://github.com/worldfnd/whir/tree/60dc2ad5dc01fe0c7a125bb66031dfa0eba08dc2). The local build enabled parallel execution and software SHA-256, used a compatible parallel dependency lock and added fixed public inputs, benchmark salts, gate receipts and timing instrumentation. The comparator executable had SHA-256 digest `6cd61bcf99d58ec212fa2d40b9f8577bddc1fbdff53ae5cb3492f8d14d903667`. This repository includes its measurements only. An unmodified upstream checkout may give different timings or transcripts.

| Label | Initial inverse rate | Adaptive weight | Draws by table |
| --- | ---: | ---: | --- |
| jb32 | 8 | 0.5 | 78, 78, 46, 33 |
| jbsize | 16 | 0.03 | 58, 38, 29, 23 |
| jb96 | 16 | 0.025 | 58, 38, 26, 21 |

The comparator used `WHIR_BENCH_POINT=7`, the seed as `WHIR_BENCH_SALT`, eight Rayon workers, and the following command with R equal to the base-two logarithm of the initial inverse rate and W equal to the weight.

```text
main -l 129 -p 18 -d 20 -e 1 -r R -i 5 -k 4 --decoding-regime Johnson -f Goldilocks3 --hash Sha2 --schedule adaptive:W --reps 100
```

JB32 matches the initial rate and first leaf width. JB96 was selected for communication near 96 KiB in expectation. These comparisons do not establish equivalent security guarantees or optimal tuning.
