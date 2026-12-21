# Windows comparison with Plonky3 WHIR

[Table 6](cells.tex) and [Figure 8](duelplot.tex) report experiment D in Appendix I of the [full paper](../../hybrid/Column_Switch_Hybrid_Rev2.pdf), pages 79–80. Each point summarizes 28 runs. Section 7 reports Hybrid on Linux in a [separate experiment](../linux_frontier.tex).

For the underlying measurements, extract the [reproduction archive](../../hybrid/Column_Switch_Hybrid_Rev2.zip) and run these commands in its `duel/` directory with Python 3.12.

```sh
python -B bench.py check data
python -B report.py --check
python -B plot.py --check
```
