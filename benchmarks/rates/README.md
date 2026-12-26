# WHIR rate schedules · Rev. 11.2

[Scored observations](measured/raw.csv) · [Warm-ups](measured/warmup.csv) · [Host and compiler](measured/environment.json) · [Medians](summary/summary.csv) · [Paired ratios](summary/pairs.csv) · [Rates and queries](summary/profiles.csv)

## What changes when the code rate stays fixed?

One input is a dense table of $2^{20}$ base-field elements and a single random 20-coordinate base-field point embedded in the extension. Each method commits once and opens once. This experiment covers the single-opening protocol in [§6](../../paper/Rational_Switch.pdf). The multi-point engine, the [Tokyo measurements](../tokyo/) and the [earlier first-call study](../first/) have separate measurements.

The 16 Plonky3 WHIR configurations are the product of three choices.

| Choice | Values | Meaning |
| --- | --- | --- |
| Estimate and initial rate | J2, J4, J8, C2 | Johnson at 1/2, 1/4, 1/8, or conjectured capacity at 1/2 |
| Fold lengths | 53, 4 | Remove five variables then three per round, or four throughout |
| Subsequent rates | A (`auto`), F (`flat`) | Use the upstream schedule or retain the initial rate |

With an automatic schedule, a fold of length $f$ increases the log inverse rate by $f-1$. With a fixed rate, later tables are shorter but take more queries. For example, C2-53 moves from 129, 25, 18, 14 queries to 129 in each of the four rounds. On all 576 comparisons matched by field, seed, estimate, initial rate and fold lengths, fixed rates reduced proving time and increased bytes. The count is 72 inputs times eight schedule pairs.

### Paired results

Divide each method's time or bytes by Standard v4 on the same field and seed. Take the median of the 36 ratios in each field. A ratio greater than one favors v4. Times and sizes below are ratios, with no rounding before aggregation.

| WHIR setting | BabyBear prove | KoalaBear prove | BabyBear bytes | KoalaBear bytes |
| --- | ---: | ---: | ---: | ---: |
| J8-53-A | 8.924 | 8.876 | 1.261 | 1.264 |
| J8-53-F | 1.923 | 1.948 | 1.881 | 1.880 |
| J2-53-F | 1.006 | 1.011 | 4.162 | 4.168 |
| C2-53-F | 0.890 | 0.900 | 2.351 | 2.355 |

Within each family we choose a single setting minimizing median proving time across the field's inputs. Both 18-seed blocks independently selected J2-53-F and C2-53-F in both fields. This ranking only covers the tested grid. For J2-53-F the middle half of paired time ratios spans 0.944–1.052 on BabyBear and 0.952–1.051 on KoalaBear. These observations support similar proving times. C2-53-F proved faster than v4 on 33 and 31 of 36 inputs, respectively.

Standard sent fewer bytes than every WHIR setting on all 72 inputs. Its first check took less time than all 16 on 69 inputs. Against Taylor–RAA, adding one first check to proving favored Standard on 62 of 72 inputs.

## Replay the archived measurements

Run from the repository root with Python 3.12 and its standard library. On Windows, use `python` for `python3`.

```sh
python3 -B reproduce.py
python3 -B benchmarks/rates/audit.py --out generated/rates
```

The first command checks the [repository manifest](../../SHA256SUMS) and all studies. The second runs just the [schedule audit](audit.py), compares the three reconstructed CSVs with the published files and writes a separate copy. Omit `--out generated/rates` to perform the checks without writing files.

- **Inputs.** A Windows 11 Core Ultra 5 125H ran 18 methods in fresh processes, including Standard and Taylor–RAA. Each field has two blocks of 18 seeds, 72100–72117 and 72118–72135. All 1,296 scored processes are included. Seed 71100 supplies 36 excluded warm-ups. The field order alternates, with KoalaBear's method sequence offset by nine positions in the rotation. Each method occupies each slot once per block, and each ordered pair of distinct methods is adjacent once.
- **Controls.** Eight workers prove with native CPU features. One pinned worker checks the proof 21 times. The audit checks both verifier CPU readings, rejection of the tampered proof, schedule balance, query vectors, configuration stability and 144 reference proof lengths. The timing export omits statement and proof digests. The full logs were checked against the input fingerprints and [deterministic reference proofs](../cst2-linux/reference.csv) before export. Fresh runs repeat these checks.
- **Accounting.** The input times are nanoseconds. [summary.csv](summary/summary.csv) reports milliseconds and KiB. For each process, `P = C + O` adds commitment and opening, including work search. Setup `S`, fixture creation, public evaluation and verification are separate. `F` measures the first verification immediately after proving. `R` averages calls 2–21 and `V` averages all 21. `PF = P + F` is computed within a process. F in a method suffix denotes a fixed rate.
- **Pairing.** [pairs.csv](summary/pairs.csv) reports the median ratio, strict v4 win count and nearest-rank quartiles. Ties give neither side a win. Each row of [profiles.csv](summary/profiles.csv) gives three subsequent log inverse rates, four query counts, the upstream algebraic estimate and maximum work bits.
- **Wire and verification.** Sizes include the commitment and exclude the public point and value. WHIR times verification of an in-memory proof. The measured length adds the Postcard lengths of its commitment and inner proof, with serialization outside the timers. The outer object adds 35 bytes for the supplied evaluation. v4 packs bytes while opening and decodes them while verifying. The two systems use degree-eight and degree-six challenges respectively. All WHIR profiles use SHA-256, a per-term target of 130 and a work budget of 11. Transcripts, estimates and work accounting differ, so the benchmark cannot establish equal security.

## Collect a fresh panel

Use a clean checkout, Rust 1.99.0 with Cargo and a native linker, and an otherwise idle x86-64 host. The recorded run used Windows 11 with MSVC. The [build script](build.py) checks the [original distribution](../cst2-linux/SHA256SUMS), copies the three crates and instruments only those copies. The [patch](timers.patch) shows the timer and schedule changes. Cargo builds with locked dependencies, native CPU features and thin LTO. The WHIR driver uses the parallel feature at [Plonky3 revision 0d803737](https://github.com/Plonky3/Plonky3/tree/0d803737b681774186cd283b1fd2d8e493655c82).

Run the following in the repository root. Use new directories and choose eight logical CPUs available to this process. Set `--cpu` to one of them. The example reproduces the recorded mask.

```sh
python -B -X utf8 benchmarks/rates/build.py benchmarks/cst2-linux work/rates
python -B -X utf8 benchmarks/rates/run.py work/rates fresh/rates --cpus 0,1,10,11,12,13,14,15 --cpu 12 --seeds 36
python -B -X utf8 benchmarks/rates/audit.py fresh/rates --out fresh_summary/rates
```

Online builds require access to crates.io and GitHub or a populated Cargo cache. For a local vendored build, append `--vendor PATH` to the first command. The directory must contain the matching `vendor/` tree and `.cargo/config.toml` with `directory = "vendor"`. The public repository excludes those dependencies and all executables.

Use `--seeds 18` for one complete block. Passing the fresh data directory to the last command enables the full statement and proof checks. It reports the new rankings without requiring identical timings or winners. Keep the generated folders separate from the historical records.
