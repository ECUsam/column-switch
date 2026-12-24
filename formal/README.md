# Rational Switch in Lean 4

The [two-table algebra](switch/) is a separate development. Its 42 theorems cover selected algebraic statements for the rational tail and linear head. In [Rev5](../paper/Rational_Switch_Rev5_Main.pdf) the distinct-challenge bound is Lemma 5.2. The proof uses a given common rational representation. The complete two-table extraction statement in Theorem 5.1 remains a paper proof.

[WorkLedger](../review/) adds four independent declarations for the final cost inequality. They assume the local probability and count estimates.

## Frozen Hybrid development

The guide below uses Rev3 numbering. Its Theorem 5.2 corresponds to Theorem 6.2 in Rev5. These results concern the recursive, three-table protocol.

> **AI generated all original content.** Humans only set the research direction. [AI use disclosure, p. 21](../paper/Column_Switch_Hybrid_Rev3_Main.pdf#page=21)

**[Review Theorem 5.2](REVIEW.md) · [中文审阅指南](REVIEW.zh-CN.md)**

Start with the [shared hypotheses](v17/V17Frozen.lean#L22-L36). Both theorems bound the chance that some accepted opening fails to yield the unique witness with the claimed evaluation. They differ in how the extractor obtains the public setup.

| Setup | Lean proof | Complete statement |
|---|---|---|
| Fully charged | [`V17Frozen.paper`](v17/V17Frozen.lean#L38-L47) | [All arguments](v17/audit/signatures17.txt#L1416-L1433) |
| On demand | [`V17Frozen.indexed`](v17/V17Frozen.lean#L51-L59) | [All arguments](v17/audit/signatures17.txt#L1434-L1449) |

For the failure event, read [`Batch.bad`](v17/DualDocket.lean#L50-L53), [`Checks`](v17/DualPacket.lean#L61-L70) and [`correct`](v17/ReverseChain.lean#L45-L47). For the execution assumptions, see [`Source`](v17/V17Register.lean#L195-L204), [`Nodes`](v17/PermCells.lean#L49-L77) and [`Matches`](v17/OnlineLoss.lean#L53-L54).

The [review guide](REVIEW.md) maps these assumptions to the typed experiment. The [V17 freeze notes](evidence/CST2_Lean_V17.md) record the scope of the original build.

## Reading the proof

| Paper | Source |
| --- | --- |
| Exact agreement supports | [Weighted counting](v17/Projection.lean#L318) and [two independent anchors](v17/MotherTable.lean#L45) |
| Early selection | [Invariant coefficient](v17/Switch.lean#L64) and [the lower-degree obstruction](v17/Switch.lean#L112) |
| Code certificates | [ArkLib head bound](v17/DualHeadArk.lean#L10), [tail list cost](v17/V17Cost.lean#L49) and [setup bound](v17/V17Setup.lean#L32) |
| Theorem 5.2 | [First-read correspondence](v17/V17Register.lean#L201) and [composition](v17/V17Final.lean#L37) |

[All 3,285 results](v17/theorems.tsv) · [V17 freeze record](v17/FREEZE.json) · [中文冻结说明](v17/CST2_Lean_Roadmap.md)

### How the numerical bounds enter the proof

- **Theorem 4.1.** [Weighted counting](v17/Projection.lean#L318) and [extension](v17/Projection.lean#L352) assume $L<q$. This lets [`list_rank`](v17/Projection.lean#L198) derive full rank on any $T$ rows from the list bound alone. The paper obtains the same rank condition directly from $Z<T$. Every instantiated head meets the extra Lean hypothesis. For Hybrid, $q=p^2$.
- **Switch potentials.** [`HybridLocalSwitch.both`](v17/HybridLocalSwitch.lean#L34) gives $U<1$ for both switches over both fields. The [rational check](../hybrid/checks/hybrid_security.py) gives the sharper $U<2^{-91}$ and $U<2^{-170}$ in switch order.
- **Hybrid gate cost.** [`HybridLocal.main_alpha`](v17/HybridLocal.lean#L114-L116) proves $K_*\alpha\le 874/1000$ for both Bear primes. The rational script checks the same bound. [`HybridCharge.joint`](v17/HybridCharge.lean#L36-L40) uses the weaker $K_*\alpha\le 1$ from [`HybridLocal.bounds`](v17/HybridLocal.lean#L126-L130), which applies across profiles.

## Reproduction

The [V17 tree](v17/) preserves every frozen Lean source file, the theorem index and the original build logs. This distribution excludes two manuscript fragments and their two checksum entries. The [frozen Lean source digest](v17/FREEZE.json) is unchanged.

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

| Value of `--part` | CST2 modules | CST2 results | ArkLib modules | Scope |
|---|---:|---:|---:|---|
| `v17` | 403 | 1,838 | 146 | Both Theorem 5.2 entry points and their dependencies |
| `all` | 722 | 3,285 | 146 | Entire project |

The [verifier](v17/verify.py#L153-L214) compiles in a temporary directory and prints axiom reports. It leaves the archived signatures unchanged. The [original build record](v17/README.md#L49-L53) distinguishes a fresh 76-module core build from 59 modules rechecked against earlier interfaces.

### Reported clean rebuild

A reviewer reported a clean `--part v17` build on a separate machine using the pinned prebuilt package interfaces. Starting with an empty build directory, the run compiled all 403 CST2 modules and 146 bundled ArkLib modules needed by [both entry points](v17/V17Frozen.lean). It took about 41 minutes and exited with status 0.

```text
PASS 403 modules, 1838 theorems
```

The count on this line covers CST2 only. For each entry point the reviewer reported exactly `propext`, `Classical.choice` and `Quot.sound`. The additional 319 CST2 modules selected by `--part all` were outside this run. The reviewer’s raw log is not included here. The archived logs document the original build.

## Scope and attribution

The proof covers the typed experiment. Rust parsing, compiled binaries and concrete hash implementations remain outside its scope. See the [ArkLib notice](v17/ARKLIB_NOTICE.md) for the scope of the bundled [license](v17/LICENSE).
