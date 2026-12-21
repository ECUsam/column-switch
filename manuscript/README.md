# Column Switch manuscript

[Main text and references](../hybrid/Column_Switch_Hybrid_Rev2_Main.pdf) · [Complete paper](../hybrid/Column_Switch_Hybrid_Rev2.pdf) · [Appendices](../hybrid/Column_Switch_Appendices.pdf)

This directory contains the inputs for Hybrid Rev2 v8. The figures and table rows are already generated. Building the paper requires only a LaTeX installation.

## Source guide

| Topic | Source |
|---|---|
| Main text, Theorem 5.2 and bibliography | [Column_Switch_Revised.tex](Column_Switch_Revised.tex) |
| Two anchors and the head list bound, Appendix D.2 | [mother.tex](mother.tex) |
| Hybrid extraction and execution laws, Appendix D.3 | [hybrid.tex](hybrid.tex) · [PDF excerpt](../hybrid/Column_Switch_Appendix_D3.pdf) |
| Linux measurements, Figure 6 and Table 4 | [Scatter plots](linux_frontier.tex) · [Table rows](linux_head.tex) · [Coordinates](../hybrid/linux_frontier.csv) |
| Earlier Windows comparison, Appendix I | [Experiment D](duel/README.md) |

## Build with pdfLaTeX

Run the following commands in this directory. The first three passes resolve the cross-references. The last two commands extract pages 1–22 and 23–95 from the complete paper.

```sh
pdflatex -no-shell-escape -halt-on-error Column_Switch_Revised.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Revised.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Revised.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Main.tex
pdflatex -no-shell-escape -halt-on-error Column_Switch_Appendices.tex
```

A standard TeX Live installation with Latin Modern, AMS packages, microtype, mathtools, booktabs, graphicx, enumitem, xcolor, TikZ, adjustbox, array, hyperref and pdfpages suffices. The [reproduction archive](../hybrid/Column_Switch_Hybrid_Rev2.zip) includes the measurement logs and the programs that regenerate the figures and tables.

## Third-party files

- Springer-Verlag, [LLNCS 2.26](https://ctan.org/pkg/llncs), 25 February 2025. The [document class](llncs.cls) is unchanged and distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- Heiko Oberdiek and the Oberdiek Package Support Group, [aliascnt 1.7](https://ctan.org/pkg/aliascnt), 8 March 2026. The [style file](aliascnt.sty) is unchanged and distributed under the [LaTeX Project Public License 1.3c](https://www.latex-project.org/lppl/lppl-1-3c.txt) or later. The [source and documentation](aliascnt.zip) are the original `licenses/aliascnt.zip` from the reproduction archive.
