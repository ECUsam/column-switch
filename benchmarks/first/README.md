# First verification and WHIR parameters

**Historical study · 20 seeds per field.** All eight WHIR choices below use
automatic rates. The Rev. 11.2 [16-setting comparison](../rates/) measures
automatic and fixed rates on 36 seeds per field in a separate run.
The methods called J2-53 and C2-53 here correspond to J2-53-A and C2-53-A.

[Summary](summary.csv) · [Paired differences](paired.csv) · [WHIR parameters](profiles.csv) · [Timings](local/raw.csv) · [Environment](local/environment.json)

How much does the first verification cost just after proving? Each process produced one proof, timed the first verification, then verified that proof twenty more times. The experiment ran on a Windows 11 Core Ultra 5 125H. Startup time is excluded and caches were left in their post-proving state. The [Tokyo study](../tokyo/) used a different host and reports a mean over 21 checks per process. Analyze the two studies separately.

## Reading the results

The entries below are medians over 20 processes per method and field, in milliseconds. Each process contributes one observation. One pinned worker handled verification. Rational Switch and Taylor–RAA decode packed bytes. WHIR verifies an in-memory object.

| Field | Method | First call | Mean of next 20 | Prove + first call |
| --- | --- | ---: | ---: | ---: |
| BabyBear | Rational v4 | 0.448 | 0.343 | 26.315 |
| BabyBear | Taylor–RAA | 2.998 | 2.061 | 28.896 |
| BabyBear | WHIR-J8-53 | 0.688 | 0.499 | 195.797 |
| BabyBear | WHIR-C2-53 | 0.654 | 0.488 | 60.817 |
| KoalaBear | Rational v4 | 0.437 | 0.357 | 26.859 |
| KoalaBear | Taylor–RAA | 2.958 | 1.962 | 28.719 |
| KoalaBear | WHIR-J8-53 | 0.707 | 0.482 | 194.864 |
| KoalaBear | WHIR-C2-53 | 0.633 | 0.468 | 60.622 |

The last column adds commitment, opening and first verification **within each process** before taking the median. On matched inputs, v4 had a lower total than Taylor–RAA on 18 of 20 BabyBear inputs and 17 of 20 KoalaBear inputs. Compare all ten methods in [summary.csv](summary.csv). The table shows the two WHIR configurations used in Tokyo.

## Why these WHIR settings?

J8 uses the Johnson estimate and matches the Standard head rate of $1/8$. C2 uses the conjectured capacity estimate at rate $1/2$. Comparing J2, J4 and J8 varies rate while holding the estimate fixed. Comparing J2 with C2 holds the rate fixed. The suffix `53` means five variables on the first fold and three thereafter. The suffix `4` means four throughout.

The eight settings use octic challenges, a 130-bit per-term target and an 11-bit work budget. [profiles.csv](profiles.csv) gives the actual query vectors, proof-of-work maxima and upstream estimates. This experiment measures sensitivity to those settings. It does not establish a global optimum or security equivalence.

## Sensitivity to the WHIR configuration

J2-53 has the lowest median proving time of the six Johnson settings in both fields. To see how much the choice matters, divide each WHIR proving time by the v4 time for **the same field and seed**. For the second row, take the minimum ratio across all eight settings separately for each input. Then take the median of the 20 ratios per field.

| WHIR proving time divided by v4 proving time | BabyBear | KoalaBear |
| --- | ---: | ---: |
| J2-53 on every input (automatic rates) | 2.412 | 2.352 |
| Fastest of eight on each input | 2.248 | 2.266 |

The second row allows hindsight. It uses 40 paired inputs in total. On all 40, v4 spent less time proving and sent fewer bytes than every measured WHIR configuration. Its first verification was faster than all eight on 18 of 20 BabyBear inputs and 20 of 20 KoalaBear inputs. The [Tokyo study](../tokyo/) measured only J8-53 and C2-53. Keep the host comparisons separate.

Run `python3 -B benchmarks/compare.py` at the repository root to reconstruct the ratios and counts from [the timing records](local/raw.csv).

## Replay the public records

From the repository root with Python 3.12, run

```sh
python3 -B reproduce.py
```

To write just the three tables to a new directory, run

```sh
python3 -B benchmarks/first/analyze.py --numeric benchmarks/first/local benchmarks/cst2-linux generated
```

The [400 retained records](local/raw.csv) cover seeds 72100–72119 in both fields. The [20 warmups](local/warmup.csv) use seed 71100 and are excluded. Field order alternates. Each method occupies each slot once and each ordered pair of distinct methods is adjacent once per ten-seed block. The replay checks that schedule, worker counts, CPU labels, tamper rejection, time accounting, 80 reference lengths and the recorded summaries. The public timing export omits workload and proof digests. Pairing uses field and seed.

For each process, `P` is commitment plus opening. `V1` is the first call, `V20` is the mean over the remaining 20 calls, and `V21` is the mean of all 21. `PV1` and `PV21` add the respective cost to `P`. Times in the input CSVs are nanoseconds. KiB includes the commitment. Each delta in [paired.csv](paired.csv) subtracts v4 from the named method on each matched input before summarizing. A positive time delta favors v4.

## Collect a fresh panel

On Windows x86-64 with Rust 1.99.0, a native linker and access to the pinned dependencies, choose eight available logical CPUs and a verifier CPU in that set. The example uses the recorded mask. Run in the repository root with new output directories.

```sh
python -B -X utf8 benchmarks/first/build.py benchmarks/cst2-linux work
python -B -X utf8 benchmarks/first/run.py work fresh --cpus 0,1,10,11,12,13,14,15 --cpu 12 --seeds 20
python -B -X utf8 benchmarks/first/analyze.py fresh benchmarks/cst2-linux fresh_summary
```

The builder checks [the original distribution](../cst2-linux/SHA256SUMS) and adds [timestamps and reporting](timers.patch) to copies of the drivers under `work/`. The original Rust files stay unchanged. Fresh runs retain workload fingerprints and reference proof digests. Omit `--numeric` for these runs to check them. Neither machine-dependent timings nor executable hashes are expected to match across hosts.
