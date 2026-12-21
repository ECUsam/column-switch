# Column Switch in Lean 4

Anonymous CST2 supplement · Revision 14 · 20 December 2026

The new proof concerns the Hybrid parameters in Appendix D.3. For the original 108 head draws, `CST2.HybridArkBridge.finite` proves a list bound of **162,578,044,189**. This is a finite instance of the shifted-height interpolation theorem from the bundled ArkLib sources. The result applies to both BabyBear and KoalaBear characteristics. It removes the scalar list-size hypothesis from the two-anchor head estimate.

## Reproduce

Use Python 3.11 or later and Lean 4.36.0. The first two commands require only Python. The others use `lean` and `git` on PATH. Replace `PKGS` with the parent directory of the prebuilt Lake packages pinned in `versions.json`, usually `.lake/packages` in a compatible checkout. Run from the extracted archive root.

```sh
python -B evidence14.py
python -B verify.py --plan --part hybrid
python -B verify.py --packages PKGS --part head14 --jobs 3 --threads 1
python -B verify.py --packages PKGS --part hybrid --jobs 3 --threads 1
python -B verify.py --packages PKGS --part all --jobs 3 --threads 1
```

Choose one scope per proof run. `head14` checks the shifted-height proof through the conditional fee, `hybrid` checks all 38 new modules and their local dependencies, and `all` checks every CST2 module. The three scopes rebuild the bundled upstream closure. `hybrid-light` skips both ArkLib clients and thus skips the discharge of the original scalar bound. Its Johnson route remains complete at the head. `cold14` reproduces the initial 132-module selection. `core14` selects the finite-experiment theorem alone with its dependencies.

Each verification builds in a fresh temporary directory. CST2 warnings are errors. Each indexed declaration is checked using `#print axioms`. No precompiled CST2 modules or machine-specific paths are bundled. The prebuilt Mathlib dependencies are external. The offline evidence check validates the digests, reports and index without invoking Lean.

## What changed

| Entry point under `CST2` | Scope |
| --- | --- |
| `HybridArkBridge.finite` | Proves the original scalar list bound via the actual imported theorem. `scalar` weakens the bound to the old cap for compatibility. |
| `HybridDKT.list_on_slots` | Transfers the finite bound to any visible row subset with any fixed bijection of coefficient indices. |
| `HybridArkBridge.certified_tight` | Gives a valid anchor pair and bounds the joint bad set, including anchor-dependent claims before projection. |
| `HybridArkHistory.conditional` | Bounds the probability on a fixed pre-anchor history. Requires refinement, fixed anchor values on the refined history, fresh atom bounds at each stage and event containment. |
| `HybridJohnson.strict`, `HybridJohnson.certified` | Prove the alternative bound of 16,384 at agreement 32,768 and the two-anchor statement with a conservative cap of 16,385. The schedules are distinct profiles. |
| `HybridLocal.bounds`, `HybridLocalSwitch.rows` | Check both primes, the five parameter choices, and the twelve switch and fold cases. |
| `HybridRaw.D_le_M`, `HybridExperiment.replay` | Derive the count inequality for raw queries with repeats and reconstruct frozen openings and unique work receipts under the parser conditions. |
| `HybridTargetsTape.expected` | Derives an expected tree charge from online histories with 47 tree levels and at most 212,990 starting states. |
| `HybridLocalSetup.certified` | Bounds rejection overflow by 2⁻¹⁶⁹ using the uniform marginal law of each row tape. |
| `Hybrid.certified`, `Hybrid.indexed` | Combine tree, gate, setup and permutation charges per path. Indexed setup allows up to 122,881 private calls. |
| `HybridOnline.full` | Uses per-node cell partitions to relate a fully charged permutation program to the simulated experiment. |

## Reading the proof

The main head path imports `finite_firstOrder_list_bound_of_heightSlotCount_sharp`. `HybridArkBridge.sharp` discharges the specialization `HybridArkEstimate.Sharp`, and `finite` rounds down its output. The separate `HybridDKT.certified` adapter takes `FirstOrder51` as an explicit argument to mirror the paper. The new direct path needs no such argument. The pinned upstream revision and its license are documented in `ARKLIB_NOTICE.md`.

For 1 ≤ t ≤ 2¹²⁸ the composition result gives a bound strictly below 0.843751 t / 2¹²⁸ under its hypotheses. Inspect `HybridExperiment.View`, `GateCharge.Log`, `Hybrid.SoundOff`, `HybridOnline.Run` and `PermCells.Nodes` before interpreting this inequality. The result does not construct a complete Hybrid execution from Rust or an arbitrary adversary. A caller still supplies the causal transcript, consistent parsing and budgets, fresh conditional draw laws, failure-event containment, the remaining local gate bounds, the tail-code setup estimate and extraction correctness off the bad events. `HybridArkHistory.conditional` discharges a combined head fee under its stated draw and containment hypotheses. It does not justify conditioning on a transcript selected after the projection draw. The idealized primitives remain model assumptions.

## Evidence

The 537 prior CST2 sources are unchanged. This revision adds 38 modules and 193 named results for a total of 575 modules and 2,706 results. The 146 upstream files are counted separately. `cold14.log` records 132 modules and 700 results in a clean build. `extra14.log` records the remaining 24 modules of the Hybrid closure using previously compiled dependencies whose source digests were checked. The 156 modules together cover all additions. Earlier reports cover the unchanged files outside this scope.

`audit/CheckV14.lean` imports the new modules together. `v14-axioms.log` records all 193 dependencies on Lean axioms. `signatures.txt` includes the new theorem signatures and key hypotheses. `theorems.tsv` gives exact source locations, and `lean-check.log` accumulates historical and current checks. `history/README13.md` preserves the previous scope. The archive contains neither benchmark updates nor a new manuscript.
