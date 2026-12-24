# Rational Switch · Theorem 5.1

This directory checks the numerical assumptions and the last algebraic step of the classical two-table proof. It concerns exactly one of four 31-bit profiles on one field, fixed before oracle access. It does not certify concrete hashes, compiled binaries, a joint choice among profiles, P1 or quantum queries. The separate [readout development](../formal/switch/) retains its own 42 declarations.

## Reproduction

Run these commands from this directory. The first requires Python 3.12 and the standard library. The second requires Lean 4.36.0 and the prebuilt dependencies in `../formal/switch/.lake/packages` at the revisions in the switch lockfile. To select an existing cache, pass `--packages PATH`. To populate a fresh cache, run `lake exe cache get` in the switch directory first.

```sh
python3 -B check.py
python3 -B check_ledger.py
```

* [independent.py](independent.py) uses no implementation or earlier certificate imports. It isolates the positive root of the lower branch of [DKT](https://eprint.iacr.org/2026/2056) by integer bisection. It checks the parameter rounding, counts coefficient columns in reverse order, recomputes the head and tail estimates, and walks the actual Merkle levels. The external scalar theorem is an input.
* [bounds.csv](bounds.csv) records the exact comparisons as outward-rounded decimal bounds. K is 2^128. K_head covers anchors plus projection. K_alpha is the maximum per-work charge scaled by K. K_endpoint_0 and K_endpoint_half refer to the two extreme fractions of work finals. The last column includes the commitment. The column z_bits is an integer such that the multiplier exception is strictly below 2^(-z_bits).
* [WorkLedger.lean](WorkLedger.lean) proves four statements over the rationals. They combine tree and permutation counts, reduce a stopped path to two endpoints and derive the strict 0.522 coefficient given the stated input inequalities. [work-audit.txt](work-audit.txt) records the compiler, dependencies and axiom audit. These lemmas take local costs and counting laws as hypotheses. A checked inequality on a stopped history is distinct from a conditional error probability at that history.

The probabilistic reduction, event assignment and joint sampling law remain mathematical arguments. These checks are AI-generated internal review artifacts. No external peer endorsement is implied.
