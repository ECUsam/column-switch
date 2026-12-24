# Rational Switch

> [!IMPORTANT]
> **AI generated all original content.** Humans only set the research direction.

## [Rational Switch. Two-Table Multilinear Commitments from Exact Agreement Supports](Rational_Switch_Rev5_Main.pdf)

Rev5 contains the main text and references, pages 1–28. See the [two-table theorem](Rational_Switch_Rev5_Main.pdf#page=14), [readout proof](Rational_Switch_Rev5_Main.pdf#page=17), [paired times](Rational_Switch_Rev5_Main.pdf#page=25), [paired differences](Rational_Switch_Rev5_Main.pdf#page=26) and [disclosure](Rational_Switch_Rev5_Main.pdf#page=27).

| Topic | Rev5 | Rev3 | Artifact |
|---|---|---|---|
| Two-table extraction | Theorem 5.1 | — | [Finite checks](../benchmarks/certificates/) |
| Rational readout | Lemma 5.2 | — | [Lean linkage theorem](../formal/switch/TailDirect.lean) |
| Recursive Hybrid | Theorem 6.2 | Theorem 5.2 | [Frozen Hybrid guide](../formal/REVIEW.md) |
| Six methods on two fields | Table 5 and Figure 6 | — | [Tokyo Linux](../benchmarks/tokyo/) |
| Earlier Hybrid trial | Appendix N in the full draft | Table 4 and Figure 6 | [Earlier study](../benchmarks/#earlier-hybrid-study) |

The Lean linkage theorem assumes a fixed common rational representation. It proves one algebraic step. The [scope notes](../formal/switch/) describe the remaining proof obligations. All results assume the hypotheses of the corresponding paper statements.

## [Column Switch · Rev4](Column_Switch_Rev4_Main.pdf)

The [previous 27-page edition](Column_Switch_Rev4_Main.pdf) introduced the two-table protocol. Rev5 changes the paper title, spells out how to reconstruct the parent and separates the two counting arguments. The proof checks include [four additional Lean declarations](../review/). The frozen driver and experimental data are unchanged.

## [Multilinear Commitments from Exact Agreement Supports](Column_Switch_Hybrid_Rev3_Main.pdf)

Hybrid Rev3 includes the main text and references, pages 1–22. Its [disclosure](Column_Switch_Hybrid_Rev3_Main.pdf#page=21) is on page 21.

All public editions retain appendix numbering from the full manuscripts. The appendices and LaTeX sources are omitted. References to material outside the Rev5 public edition have no active PDF links.

[Lean](../formal/) · [Rust](../benchmarks/cst2-linux/) · [Offline checks](../README.md#reproduction)
