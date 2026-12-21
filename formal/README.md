# Hybrid in Lean 4

Start with [V17Frozen.paper](v17/V17Frozen.lean#L38) for full setup or [V17Frozen.indexed](v17/V17Frozen.lean#L51) for on-demand setup. Both bound the same [extraction failure event](v17/DualDocket.lean#L70) for the typed Hybrid experiment on BabyBear and KoalaBear.

## Reading the proof

| Paper | Source |
| --- | --- |
| Exact agreement supports | [Weighted counting](v17/Projection.lean#L318) and [two independent anchors](v17/MotherTable.lean#L45) |
| Early selection | [Invariant coefficient](v17/Switch.lean#L64) and [the lower-degree obstruction](v17/Switch.lean#L112) |
| Code certificates | [ArkLib head bound](v17/DualHeadArk.lean#L10), [tail list cost](v17/V17Cost.lean#L49) and [setup bound](v17/V17Setup.lean#L32) |
| Theorem 5.2 | [First-read correspondence](v17/V17Register.lean#L201) and [composition](v17/V17Final.lean#L37) |

The [theorem signatures](v17/audit/signatures17.txt) expose the execution hypotheses. Both entry points require [Source](v17/V17Register.lean#L195), log counts and online consistency. Full setup requires a permutation simulation law. Indexed setup requires [Matches](v17/OnlineLoss.lean#L53) for the joint output and query count, plus a bound on each execution path. [Appendix D.3](../hybrid/Column_Switch_Appendix_D3.pdf) gives the handwritten arguments for Source and Matches. Verification of Rust parsing, compiled binaries and concrete hash implementations remains outside this model.

## Reproduction

The [complete V17 tree](v17/) preserves every file in the [frozen archive](../hybrid/CST2_Lean_V17.zip), including its original line endings and build logs. From the repository root, check the stored evidence and inspect the dependency plan with Python 3.11 or later.

```sh
cd formal/v17
python -B evidence17.py
python -B verify.py --plan --part v17
```

For a fresh build, stay in `formal/v17`, put Lean 4.36.0 and Git on PATH and replace `PKGS` with the prebuilt package directory matching [versions.json](v17/versions.json).

```sh
python -B verify.py --packages PKGS --part v17 --jobs 3 --threads 1
```

The [freeze record](v17/FREEZE.json) counts 722 project modules and [3,285 indexed results](v17/theorems.tsv). It distinguishes the 76-module fresh core build from the 59 modules recompiled against earlier interfaces. See the [ArkLib notice](v17/ARKLIB_NOTICE.md) for attribution and the scope of the bundled [license](v17/LICENSE).
