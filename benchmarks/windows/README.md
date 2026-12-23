# Six-way Windows comparison

Run `python -B audit.py` to rebuild the table from the public numerical columns. The output gives field, method, median proving time, median verification time, verification P95, median KiB, median setup plus proving time, and the median paired ratio of proving time to v4. Times are in milliseconds. The CSV omits machine identifiers, raw program output and source archives. This script checks the table, not the underlying proof computation.

The two 24-seed rounds on 23 December 2026 used Windows 11 on a Core Ultra 5 125H with Rust 1.99 MSVC, native release code and thin LTO. Each fresh process proved one statement and verified it 21 times. The mean of those 21 timings gives one observation. The prover used eight Rayon workers. Only the serial verifier was pinned to logical processor 12. WHIR verified in-memory objects. The other four drivers verified bytes. Setup and public evaluation are outside the proving timer. Each size includes the commitment.

The [Linux suite](../cst2-linux/) reproduces the workload and adds full input digests plus explicit confinement of the verification worker. Keep platforms and verifier harnesses separate.
