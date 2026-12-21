# Column Switch in Lean 4

Anonymous CST2 research supplement, revision 11, 20 December 2026. This revision adds 35 modules and 143 named theorems and lemmas. Totals are 510 modules and 2341 named results. All 475 prior Lean sources remain byte-identical.

## Fixed opening replay

Start with `CST2.IssueConcrete.writes`. It constructs the revision 10 insertion property `FlowCertified.Writes` for a replay program over a single fixed opening with packed dimensions 5 and 14. Both Swift and Dense16 schedules are covered for the two Bear primes. The program receives a typed candidate before execution. The return type contains a single slot referencing that candidate. Unpacking returns the original object at its designated setup and fails at other setups.

The 29 controller instructions consist of one public setup frame, 22 protocol draws, three gate challenge reads and three work lookups. The scheduled post-gate draws have zero-based indices 3, 8 and 12. The first two draws are the anchor and projection. Each switch contributes five draws. The terminal stage contributes the sample, batch and eight quadratic draws. The full-word comparison includes the declared challenge and work digest. Passing thresholds and distinct challenge/nonce pairs are explicit premises. A frame may require several permutation calls.

| Entry point under CST2 | Statement |
|---|---|
| `IssueRun.run` | Reaching a cursor position provides recorded answers and successful comparisons for all prior lines. |
| `IssueSchedule.identity` | The physical positions agree with the computed 29-entry schedule. |
| `IssuePrice.prices` | Derive the ordered primitive certificates, including terminal degree checks, from algebraic and profile conditions. |
| `IssueRaw.reconstruct` | Erasing a certified packet recovers the exact opening, archive and additional requests. |
| `IssueConcrete.output_iff` | The actual sampled file has one slot exactly when there are at least 29 ticks, sufficient funds and matching replies to every instruction. |
| `IssueLiveWitness.exists_success` | For distinct keys, per-line feasibility plus adequate funds and clock are equivalent to existence of a successful tape. |
| `IssueEvent.exact_event`, `IssueEvent.bound` | Eliminate the slot and setup cast from the original failure event and bound its mass. |

For one such program with \(1\le t\le 2^{128}\) and tree and registration allowances \(a+b\le t\), the fixed-candidate failure bound is \(0.875020\,t/2^{128}\), strictly. The event still requires a nonempty output, the matching parsed setup, all authentication and decoding checks, acceptance and failed extraction. The insertion theorem supplies the entire replay trace argument. It has no external hypothesis supplying per-execution receipts or writes.

## Scope

The input still provides a fixed opening and its algebraic layout, head fee and list conditions, a valid anchor and matching star query, switch models and dimensions, terminal shape and degree bounds. Ordinary terminal acceptance is unnecessary for pricing. The field numbering, labels, finite sampler schedules and frame bounds, tree plan, child calculation and leaf decoder are parameters. The agreement corollary applies to a singleton file. It cannot establish agreement between separately generated adaptive openings on its own.

This replay does not yet cover an arbitrary adaptive prover, bad-anchor branches, nonce search, multiple candidate attempts with repeated keys or general interleaving of tree and permutation queries. The framed interpretation and the Rust byte representation still need a refinement proof. No implementation-wide claim is made for Theorem 5.1.

## Reproduction

Use Python 3.11 or newer, Lean 4.36.0 and the prebuilt dependencies pinned in `versions.json`. Replace `PATH_TO_LAKE_PACKAGES` with the dependency directory.

```sh
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part writes --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part theorem --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
```

The `writes` group includes every new module and its dependencies. The `claim` and `cursor` groups focus on reconstruction and execution. Use `revision10` for the previous terminal selection. On a memory-limited system add `--jobs 2 --threads 1`.

New modules were rebuilt strictly in three isolated batches of 22, 12 and 1, reusing compiled revision 10 dependencies and earlier checked batches. The new modules were also imported together and their axiom reports compared. The previous 475 modules were not all cold rebuilt. See `cold11.log`, `extra11.log`, `event11.log`, `lean-check.log`, `signatures.txt`, `theorems.tsv` and `SHA256SUMS`. Standard dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. Prior release notes are archived in `history/README10.md` and `history/Revision10.md`.
