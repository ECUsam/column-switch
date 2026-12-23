# Plonky3 WHIR benchmark provenance

The benchmark adapts the project's Windows WHIR timing driver to Linux.
It hashes the full input and point and isolates serial verification in one
pinned worker. Only the two Bear fields are built. All proof logic comes
from the same upstream dependency revision. There are no upstream patches.

The Plonky3 dependencies are pinned to
[0d803737b681774186cd283b1fd2d8e493655c82](https://github.com/Plonky3/Plonky3/tree/0d803737b681774186cd283b1fd2d8e493655c82).
The checkout and Cargo.lock reference the same commit. Plonky3 is copyright
2022 The Plonky3 Authors, licensed under MIT OR Apache-2.0. Its two license
texts are copied from that checkout in [licenses/LICENSE-MIT](licenses/LICENSE-MIT)
and [licenses/LICENSE-APACHE](licenses/LICENSE-APACHE). These texts apply to
the upstream dependencies. The driver manifest declares no separate license.

The comparison follows the original project's `build/duel/bench.py` profile
mapping. Both WHIR profiles use a SHA-256 backend, an initial five-bit fold
followed by three-bit folds, a per-term target of 130 and an 11-bit work
budget. J8 calls `low8` with the Johnson bound and starting inverse rate 8.
C2 calls `caplow` with the conjectured capacity bound and starting inverse
rate 2. Keep C2 separately labelled in comparisons. Neither the profile
mapping nor the upstream algebraic estimate establishes equal end-to-end
security across different protocols.
