# Paired Column Switch and WHIR experiments on Linux

Run one instance on an otherwise idle x86-64 Linux machine with at least eight
available logical CPUs, Bash, a native C linker, util-linux, GNU coreutils and
tar, Python 3.9+ and a recent stable Rust/Cargo toolchain (development build
used Rust 1.99.0). The Python programs use only the standard library. Allow
several GiB of scratch space. For exact repetition retain the compiler release
and CPU recorded with the measurements.

From a fresh source copy in this directory run

~~~sh
bash run.sh
~~~

A successful run ends with `END rc=0` and writes `results.tar.gz`. Set
`VERIFY_CPU=3 bash run.sh` to select a specific allowed logical CPU. Otherwise
the harness takes the middle entry of the sorted affinity mask. Use another
clean copy to repeat. Existing results are never silently replaced. The
launcher verifies `SHA256SUMS` before building. The three lockfiles pin
the Cargo dependency graphs. An online build needs access to crates.io and
GitHub unless the dependency cache is already complete. The separate offline
archive includes a standard Cargo vendor tree plus source replacement config.
Neither that dependency tree nor a Rust toolchain is part of the repository.

## What runs

* The independent `base` and `p1` manifests preserve the two implementations'
  original library modules. The P1 build includes only its active driver,
  linked modules and matching integration test. `base` builds Hybrid and
  rational v4. `p3sha` binds the pinned upstream Plonky3 SHA-256 backend.
  The drivers add full workload digests and a one-worker verification pool.
* Before benchmarking, both fields run library and integration tests for
  `base` and `p1` in release mode with LTO disabled. The seven benchmark
  binaries use thin LTO and `-C target-cpu=native`. Copying a native binary
  to a different CPU can cause illegal instructions.
* All six methods run on BabyBear and KoalaBear. The 12 checks with seed
  71100 are separate from the two 24-seed rounds, 72100–72123 and 72124–72147.
  Each method, field and seed starts a fresh process. A balanced Williams
  order rotates all six positions and all ordered adjacent pairs every six
  seeds per field. Each method occupies each position eight times per field.
* A public SplitMix64 stream with rejection sampling fills 2^20 base-field
  entries, then 20 base-field point coordinates. Each driver hashes the entire
  concatenation as u32 little-endian values with SHA-256 before timing. The
  harness requires the same digest, first/middle/last entries and evaluated
  value for all six methods on each input. Every process must pass the honest
  check and reject the driver's modified proof or statement.
* P1 uses one anchor, 98,304 head columns, 16,384 tail columns and a sextic
  challenge field. EAA uses 106 head queries and Taylor–RAA uses 138. Both
  use 34 tail queries. Rational v4 uses its standard 131,072 / 16,384 profile
  with 72 / 37 queries. Hybrid uses the three-table two-anchor profile.
* WHIR-J8 uses the Johnson setting at starting inverse rate 8. WHIR-C2 uses
  a conjectural capacity setting at starting inverse rate 2. Both use an
  octic challenge field, a 5-then-3 fold, a per-term target of 130, and a
  work budget of 11. The pinned driver checks an upstream aggregate algebraic
  estimate of at least 128. See [provenance](p3sha/PROVENANCE.md).
  These profiles have different assumptions and transcript conventions.
  The experiment makes no assertion of equal concrete security. The public
  seeded setup supports reproducibility and does not certify an individual
  setup instance.

## Reading the results

All times are in ms. The eight-worker Rayon prover times commit plus opening,
including work search. It excludes setup, fixture generation, the public
evaluation and verification. WHIR includes suffix witness construction in
commit and statement binding in opening. The setup-inclusive column adds the
one-time initialization. WHIR's security report and final Postcard encoding
are outside these timers. The other four methods write their wire bytes during
opening. `online_ms` adds one verification to proving and `all_ms` adds setup
as well. Neither column includes I/O or network latency.

Every serial verification uses a separate one-thread Rayon pool pinned to
one logical CPU during the measured loop. Pinning and thread creation occur
outside that loop. The log records its CPU before and after. The sample is the
mean of 21 complete verifications of a single proof, including the first one.
WHIR starts with an in-memory proof object. The Column Switch timers include
decoding from bytes. P95 is the nearest rank of the process means. Peak RSS
uses Linux wait4 in KiB, converted to MiB. It covers the entire child process,
including setup, fixture processing and auxiliary checks. Some drivers run
additional parallel and lightweight checks after the timed loop.

Communication includes the commitment and opening, excluding the public
point and value. WHIR uses the sum of the Postcard lengths of the commitment
and the inner WHIR proof. Its inclusive column also counts the evaluation
object. The other methods count their actual transmitted bytes. Summary
medians are by field. Paired ratios and percentage reductions are calculated
per seed before aggregation. Positive reduction favors the named variant.
The paired delta is variant minus baseline. Treat the two rounds separately
when checking for drift.

## Inspect or replay

The archive contains the machine configuration, compiler and test logs,
digests of source files and executables, original child logs, and CSV tables.
The repository includes `reference.csv`, the 384 deterministic commitment
plus opening digests, public values and lengths extracted from the preceding
Windows study on the same seeds. No reference timing enters the Linux results.
There is no requirement that WHIR produce byte-identical proofs across runs.

With a fresh directory containing these sources and the matching result archive

~~~sh
sha256sum -c --quiet SHA256SUMS
tar -xzf results.tar.gz
(cd results && sha256sum -c --quiet CHECKSUMS)
python3 -B audit.py results
~~~

The audit re-parses all 588 logs, recomputes the raw rows, summaries,
per-field pair statistics and separate round tables, and checks all 384
reference digests and lengths. It requires neither the original machine nor
the compiled binaries. The per-round tables are in `results/first` and
`results/second`, with pooled tables in `results/pooled`. Inspect
`results/logs/environment.txt` before comparing across hosts. The binary hash
list can only be checked against actual executables on the original build
or an exactly reproduced build. A checksum detects changed content relative
to the supplied manifest. It is not a signature.
