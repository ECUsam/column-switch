# Tokyo Linux measurements

**Table 2 · 48 seeds per field.** Both WHIR rows use automatic rates with
folds 53. The ratios in this directory apply to J8-53-A and C2-53-A on
the Tokyo host. See the [separate Rev. 11.2 study](../rates/) for the
effect of retaining the initial rate on the same inputs within that study.

The experiment uses the driver at revision
`1356c139f365606f1c19e99744ee4de0c98e765d`. The guest exposed an Intel Xeon
6982P-C with eight logical CPUs, four cores and two hardware threads per core.
The OS was Ubuntu 24.04.5 LTS on Linux 6.8.0-151-generic x86-64. Rust and
Cargo were 1.99.0 with LLVM 23.1.1, native CPU features, release mode and
thin LTO. Python was 3.12.3. The virtual CPU exposed SHA, AVX2 and AVX-512F.
This is one machine configuration. Both rounds ran on that configuration.

## Recompute

Run in this directory with Python 3.9 or newer. Only the standard library is
needed. The second command prints the complete Table 2 body as LaTeX,
including separate commit and open medians.
The third command regenerates the six interval rows for Figure 3 from the same
48 paired differences per field. The sign is Taylor–RAA minus rational v4.
Each row lists its vertical position, label, field, v4 win count, minimum,
rank 12, median, rank 36 and maximum.

~~~sh
python3 -B audit.py
python3 -B audit.py --tex
python3 -B paired_figure.py
~~~

[raw.csv](raw.csv) is the numeric subset of the 576 scored process records.
There are two fields, six methods and 48 matched workload seeds. Each record
is one fresh process. Seed ranges 72100–72123 and 72124–72147 identify the
first and second rounds. The zero-based slot follows a Williams rotation,
balancing positions in every six-seed block. The public seed generates
2^20 base-field entries followed by 20 base-field point coordinates. The
12 preliminary checks are excluded. No scored sample was trimmed.

The script checks the full schedule, completeness, positive measurements
and row-level accounting identities. It recomputes five statistics for each
pair, along with win and tie counts. All published tables must match.
The numeric export supports statistical replay. Execution logs, input
digests, proof digests and binaries are outside this release. For an
independent rerun, follow the [Linux driver instructions](../cst2-linux/README.md).

| File | Contents |
|---|---|
| [summary.csv](summary.csv) | Per-field pooled medians, nearest-rank P95 values, maximum bytes and verification means above 0.75 ms |
| [rounds.csv](rounds.csv) | Same calculations separately for each 24-seed round |
| [pairs.csv](pairs.csv) | All ordered method pairs by field for 10 metrics in each round and pooled |
| [stages.csv](stages.csv) | Stage medians and P95 values for EAA, Taylor–RAA, rational v4 and Hybrid |

For baseline A and variant B, each matched seed contributes A / B,
100 (A − B) / A and B − A to the ratio, percentage reduction and delta.
The reported values are medians of the paired numbers. A ratio above one
favors B. P25 and P75 describe ratios. Nearest ranks use the ceiling of
the requested quantile times sample count. A process mean contributes just
one observation to these statistics.

## Measurement boundaries

* Each method has eight Rayon prover workers. The measured verification
  loop runs in a separate pool with one worker pinned to one logical CPU.
  Pool creation and affinity changes are outside the verification timer.
  Each process times 21 successive checks of one proof, including the first.
  P95 is across those process means. The historical Windows driver pinned
  its calling thread and left the global Rayon pool available. Its scheduling
  controls and memory counter differ, so its results stay separate.
* `prove_ms` sums commitment and opening, including work search. `online_ms`
  adds one verification. `setup_prove_ms` adds setup to proving and `all_ms`
  adds setup to online time. These are within-process sums before aggregation.
  Input generation, public evaluation and network cost are excluded.
  `peak_MiB` uses the per-child Linux wait4 peak RSS in KiB divided by 1024
  and covers the entire process, including extra checks.
* Column Switch writes proof bytes during opening and verifies from bytes.
  `proof_bytes` includes the commitment, 56 bytes for EAA and Taylor–RAA
  and 80 bytes for v4 and Hybrid. No row includes an outer transport frame.
* For WHIR, commit includes suffix witness creation. Opening includes
  statement binding. Verification creates the transcript, observes the
  commitment, binds the public point and value and calls the upstream
  verifier on an in-memory object. Postcard serialization runs after
  verification and is excluded from both timing intervals. There is
  no deserialization cost in this path. The reported bytes are the Postcard
  lengths of the commitment (33 bytes) and inner WHIR proof added together.
  `inclusive_bytes` instead counts the commitment and complete proof object
  including the supplied evaluation. It is 35 bytes larger on every WHIR
  sample. Empty cells mean that a method did not report that counter.
* Both WHIR settings use the upstream Plonky3 SHA-256 backend, octic
  extension, initial fold of five followed by folds of three, per-term
  target 130 and work budget 11. J8 uses the Johnson bound at inverse
  rate eight. C2 uses a conjectural capacity bound at inverse rate two.
  Timing comparisons do not establish security equivalence.
* `head_ms` adds encoding and tree construction for the first table.
  The v4 encoding timer already includes some tree levels. `tail_ms` adds
  encoding and tree construction across the remaining tables. Projection,
  transposition, direction computation and work search are additional
  measured stages. These counters cover selected portions of proving.
  Medians of individual counters need not sum to total medians.

## Three observations

1. Taylor–RAA minimized the proving median in both fields, at 17.444 and
   17.686 ms. Rational v4 minimized the median including one verification
   at 18.814 and 18.836 ms, winning 44 and 46 of the 48 pairs against
   Taylor–RAA. Adding setup also favored v4 in all 48 pairs per field.
2. Against WHIR-C2, v4's paired proving speedups were 2.007× and 1.982×,
   verification speedups 1.644× and 1.609×, and byte reductions 11.93%
   and 11.97% for BabyBear and KoalaBear respectively. Each metric favored
   v4 in every pair against each WHIR setting. Pooled v4 verification P95
   was 0.298 and 0.299 ms. First-round P95 was slightly higher at 0.301
   and 0.306 ms.
3. Hybrid had the shortest first-table stage, 6.33 and 6.34 ms against
   v4's 11.63 and 11.66 ms. Hybrid's remaining tables took 7.27 and
   7.30 ms against 2.39 and 2.40 ms for v4. The full opening medians
   were 12.02 and 11.91 ms for Hybrid against 5.49 and 5.51 ms for v4.
   The ranking by first-table time alone therefore differs from the
   end-to-end ranking.
