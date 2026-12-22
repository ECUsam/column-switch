# Column Switch manuscript

> [!IMPORTANT]
> **Predominantly AI-generated work**  
> Generative AI produced most of the mathematics, code, experimental analysis, figures and text. [AI use disclosure, p. 21](Column_Switch_Hybrid_Rev3_Main.pdf#page=21)

[Main text and references](Column_Switch_Hybrid_Rev3_Main.pdf) · [Complete paper](Column_Switch_Hybrid_Rev3.pdf) · [Appendices](Column_Switch_Hybrid_Rev3_Appendices.pdf)

[Rev3 reproducibility package](Column_Switch_Hybrid_Rev3.zip) · [Appendix D.3, pp. 49–58](Column_Switch_Hybrid_Rev3_D3.pdf) · [Lean review](../formal/)

The [LaTeX sources](tex/) produce the 96-page paper. The figures and table rows are already generated. Building the paper requires only a LaTeX installation.

## Source guide

| Topic | Source |
|---|---|
| Main text, Theorem 5.2 and bibliography | [Column_Switch_Revised.tex](tex/Column_Switch_Revised.tex) |
| Two anchors and the head list bound, Appendix D.2 | [mother.tex](tex/mother.tex) |
| Hybrid extraction and execution laws, Appendix D.3 | [hybrid.tex](tex/hybrid.tex) · [PDF excerpt](Column_Switch_Hybrid_Rev3_D3.pdf) |
| Linux measurements, Figure 6 and Table 4 | [Scatter plots](tex/linux_frontier.tex) · [Table rows](tex/linux_head.tex) · [Coordinates](../benchmarks/linux_frontier.csv) |
| Handwritten execution laws and Lean interfaces, Appendix H.1 | [Correspondence table](tex/Column_Switch_Revised.tex#L3620-L3657) · [English](../formal/REVIEW.md) · [中文](../formal/REVIEW.zh-CN.md) |
| Earlier Windows comparison, Appendix I | [Experiment D](tex/duel/README.md) |

## Build with pdfLaTeX

From the repository root, build the full paper first. Three passes resolve the cross-references. The excerpts retain the printed page numbers.

```sh
cd paper/tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Revised.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Revised.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Revised.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Main.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Appendices.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_D3.tex
```

A standard TeX Live installation with Latin Modern, AMS packages, microtype, mathtools, booktabs, graphicx, enumitem, xcolor, TikZ, adjustbox, array, hyperref and pdfpages suffices. The [reproduction archive](Column_Switch_Hybrid_Rev3.zip) includes the measurement logs and the programs that regenerate the figures and tables.

## Third-party files

- Springer-Verlag, [LLNCS 2.26](https://ctan.org/pkg/llncs), 25 February 2025. The [document class](tex/llncs.cls) is unchanged and distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- Heiko Oberdiek and the Oberdiek Package Support Group, [aliascnt 1.7](https://ctan.org/pkg/aliascnt), 8 March 2026. The [style file](tex/aliascnt.sty) is unchanged and distributed under the [LaTeX Project Public License 1.3c](https://www.latex-project.org/lppl/lppl-1-3c.txt) or later. The [source and documentation](tex/aliascnt.zip) are the original `licenses/aliascnt.zip` from the reproduction archive.
