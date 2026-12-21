# Hybrid in Lean 4

**[Review Theorem 5.2](REVIEW.md) · [中文审阅指南](REVIEW.zh-CN.md)**

Start with the [shared hypotheses](v17/V17Frozen.lean#L22-L36). Both theorems bound the chance that some accepted opening fails to yield the unique witness with the claimed evaluation. They differ in how the extractor obtains the public setup.

| Setup | Lean proof | Complete statement |
|---|---|---|
| Fully charged | [`V17Frozen.paper`](v17/V17Frozen.lean#L38-L47) | [All arguments](v17/audit/signatures17.txt#L1416-L1433) |
| On demand | [`V17Frozen.indexed`](v17/V17Frozen.lean#L51-L59) | [All arguments](v17/audit/signatures17.txt#L1434-L1449) |

For the failure event, read [`Batch.bad`](v17/DualDocket.lean#L50-L53), [`Checks`](v17/DualPacket.lean#L61-L70) and [`correct`](v17/ReverseChain.lean#L45-L47). For the execution assumptions, compare [`Source`](v17/V17Register.lean#L195-L204), [`Nodes`](v17/PermCells.lean#L49-L77) and [`Matches`](v17/OnlineLoss.lean#L53-L54) with the handwritten arguments in [Appendix D.3](../paper/Column_Switch_Hybrid_Rev3_D3.pdf).

[Appendix H.1](../paper/tex/Column_Switch_Revised.tex#L3620-L3657) maps the execution assumptions to the handwritten arguments on pages 55–57. The [V17 freeze notes](evidence/CST2_Lean_V17.md) record the scope of the original build.

## Reading the proof

| Paper | Source |
| --- | --- |
| Exact agreement supports | [Weighted counting](v17/Projection.lean#L318) and [two independent anchors](v17/MotherTable.lean#L45) |
| Early selection | [Invariant coefficient](v17/Switch.lean#L64) and [the lower-degree obstruction](v17/Switch.lean#L112) |
| Code certificates | [ArkLib head bound](v17/DualHeadArk.lean#L10), [tail list cost](v17/V17Cost.lean#L49) and [setup bound](v17/V17Setup.lean#L32) |
| Theorem 5.2 | [First-read correspondence](v17/V17Register.lean#L201) and [composition](v17/V17Final.lean#L37) |

[All 3,285 results](v17/theorems.tsv) · [V17 freeze record](v17/FREEZE.json) · [中文冻结说明](v17/CST2_Lean_Roadmap.md)

## Reproduction

The [V17 tree](v17/) preserves all files in the [archive](evidence/CST2_Lean_V17.zip), including the original line endings and logs.

**Check the saved evidence.** Run from the repository root with Python 3.11 or later. The first command checks file digests, indexed declarations and recorded reports. The second lists dependencies. Both run without Lean.

```sh
cd formal/v17
python -B evidence17.py
python -B verify.py --plan --part v17
```

**Recheck the proofs.** Stay in `formal/v17`. Put Lean 4.36.0 and Git on PATH. Replace `PKGS` with the parent directory of the prebuilt Lake packages pinned in [versions.json](v17/versions.json). For example, `PKGS/mathlib` must be the pinned mathlib checkout.

```sh
python -B verify.py --packages PKGS --part v17 --jobs 3 --threads 1
```

| Value of `--part` | Project modules | ArkLib modules | Scope |
|---|---:|---:|---|
| `v17` | 403 | 146 | The 59 V17 modules, including both entry points, and their dependencies |
| `all` | 722 | 146 | Entire project |

The [verifier](v17/verify.py#L153-L214) compiles in a temporary directory and prints axiom reports. It leaves the archived signatures unchanged. The [original build record](v17/README.md#L49-L53) distinguishes a fresh 76-module core build from 59 modules rechecked against earlier interfaces.

## Scope and attribution

The proof covers the typed experiment. Rust parsing, compiled binaries and concrete hash implementations remain outside its scope. See the [ArkLib notice](v17/ARKLIB_NOTICE.md) for the scope of the bundled [license](v17/LICENSE).
