# Column Switch in Lean 4

CST2 · Private manuscript · Revision 8 · 20 December 2026

The package has 376 Lean modules and 1797 named theorems and lemmas. This revision adds 71 modules and 297 results. It preserves every Lean source file from revision 7. All declaration names below use the namespace `CST2`.

## What to check first

* `JointBare.counts` fixes the entire tape of reachable rate blocks. For each ordered Merkle log and final permutation graph, it proves equality of the two fiber cardinalities by restricting an explicit bijection. The statement needs no ledger. `JointLedger.joint` produces `KeyRefine.Joint` with replica type `Unit` once the ledger is well typed. `JointLedger.layout` and `matchesKeys` use the underlying pointwise map.
* `ExposureDense.scalar`, `ExposureDense.pair` and `SwiftSetup.exposure` construct `SetupExposure.Exposure`. They supply the labels, histories, local estimates, dimensions, multiplicity and change of measure. `DenseSetup.full` and `SwiftPack.diagonal` apply them to the three generated matrices. The Swift comparison sums over all exact-support labels. It requires \(2(m+8)M<q\), verified by `SwiftPack.size` at every required support size.
* `GeneratedRates.swift` and `GeneratedRates.dense` respectively give \(3/2^{165}\) and \(3/2^{164}\) as upper bounds on the probability that any table in one profile violates its list requirement. The field has characteristic \(p\) and size \(p^2\), where \(p=2013265921\) or \(2130706433\).
* `FramedRates.swift` and `FramedRates.dense` give those same bounds for the existence of any completed bad setup prefix at a fixed key in the simulated execution graph. No accepted opening, ledger or per-stage script is required for these estimates. They do not bound the conditional probability given completion.

The concrete schedules split a 168-byte block into 21 little-endian 64-bit words for Swift or 42 little-endian 32-bit words for Dense16. `GeneratedSchedule.swift62` samples a unit index by rejection on the low 62 bits. `dense31` draws each of two coordinates separately using the low 31 bits. The field enumeration is a fixed bijection. `SamplerRead.read` proves agreement with every successfully parsed prefix. A spare uniform factor completes the distribution on unfinished runs. Only consumed words require paths in the graph.

## Scope of the terminal theorem

Read `StreamPaper.paper` in `StreamPaper.lean`. Its conclusion for one profile and \(1\le t\le 2^{128}\) is an upper bound of \(0.875020\,t/2^{128}\) on the permutation probability of `CheckedLog.failed`, with strict inequality. `JointPaper.paper` is a variant with an independent initialization factor as the setup source.

The program in `JointProgram.lean` stamps every exit with the ordered rows of a common bounded tree plan. The permutation continuation supports coins, adaptive queries in either direction, repeated queries and cutoffs. The tree plan depends on its initialization and earlier tree answers. Representing a general interleaving that uses intermediate permutation answers to choose the next tree operation remains a separate refinement obligation.

The terminal statement still requires `JointLedger.Checks` for typing, first use, tree registration, spending and the total budget. It takes a reader, a successful setup parse for each complete opening, a frozen desk, phase scripts for accepted openings under the stated conditions, and correspondence between observed columns and the parsed head matrix. The terminal proof derives both the joint distribution and the exposure certificates internally. This remains a conditional formalization of Theorem 5.1. It does not certify a Rust parser, field representation or all protocol profiles.

## Rechecking

Use Python 3.11 or newer and Lean 4.36.0. Set the packages argument to the existing directory of compiled Lake dependencies pinned by `versions.json`.

```sh
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part theorem --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part construction --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
python -B numeric7/replay.py
```

The `theorem` selection follows dependencies of the terminal results. `construction` includes all modules added in revision 8. Smaller selections include `joint`, `exposure` and `rejection`. Use `revision7` for the previous terminal selection.

The new modules were rebuilt from source in three isolated batches against compiled earlier dependencies. See `cold8.log`, `extra8.log` and `framed8.log`. A separate import check covers all new results. Every new axiom report is a subset of `propext`, `Classical.choice` and `Quot.sound`. The 305 earlier modules were retained without a full cold rebuild. `lean-check.log` is cumulative. `theorems.tsv` gives source locations and dependencies on axioms. See `signatures.txt` for selected signatures, `SHA256SUMS` for file digests and `history/README7.md` for the earlier modules.
