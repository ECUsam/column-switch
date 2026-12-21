# CST2 finite numerical replay

Run `python -B replay.py` in this directory with Python 3.12 and the standard library. The replay checks each source file against `SHA256SUMS` and runs ten commands in separate interpreters with assertions enabled. The input files preserve their original line endings. Keep their bytes unchanged when copying them.

To repeat the archive comparison and save a UTF-8 transcript, run

```sh
python -B replay.py --paper /path/to/Column_Switch_Revised.zip --log rerun.log
```

The bundled `replay.log` was produced with Python 3.12.14. All 21 files listed in `SHA256SUMS` were byte-identical to the named ZIP entries. The archive's SHA-256 was `2d050ec5e599e071432b1efb642addd3475fa0a839d41e36a4748570b693e885`. The optional comparison checks member contents, so recompression is immaterial. The replay driver, transcript, manifest and this note accompany the original files.

## Scope

The nine profiles give two Goldilocks rows and fourteen rows over the two Bear primes. The scripts use the manuscript's analytical inequalities as inputs. Integer and rational comparisons determine the reported bounds. Printed decimals are rounded. This is a Python check of finite parameters. It provides no Lean proof of the probabilistic premises, implementation, or random sampling process.

| Profiles | Main check under `aligned/checks/` | Result |
|---|---|---|
| p79 | `gold/check.py` and `gold/heads.py` | Upward-rounded moment bounds give Z ≤ 37,785. At T = 99,514 the triple-score gap exceeds 0.00000248, giving list size < 220,000. The pairwise inequality alone fails here. |
| Indexed | `indexed/indexed.py` and `indexed/heads.py` | The Low512 certificate visits 455,471 interval boxes. The moment bound is 2^2,186,816, Z ≤ 37,702 and the list size is ≤ 823. The profile uses the looser p79 cap. |
| Fast, Block | `packed/candidate31.py --profile fast` and `packed/head_options.py --fast512` | Fast uses Z = 32,767. Block checks a paired-layer moment with weight 706 × 2^47 for Z = 36,929. The strict head list caps are 2,530 and 2,455. |
| Swift, Dense16 | `tensor/numeric.py` | The diagonal and dense scripts check the per-table support bounds. Pair and triple inequalities yield T = (35,714, 8,932, 1,580) and (32,318, 7,800, 1,362), respectively. Each list has size < 2,530. |
| Pure, Parity, Exact | `packed/controls.py` | For each field and table the script checks the evaluation root and evaluates the Johnson inequality starting at floor(sqrt(nZ)) + 1 with Z = k − 1. |

Goldilocks and the two packed heads use separate tail checks. They bound mother-code zero fractions and test the projection load, entropy margins, and finite union bounds. The scripts round logarithms outwards by integer power comparisons.

## Cross-checks

- `audit/cde_audit.py` independently checks seven p79 charges below 2^−147 apiece, projection counts and tail inequalities. For Appendix E it covers 5,834 table, rank and support combinations across both primes, plus all 2,531 hit multiplicities.
- `audit/g_audit.py` exhausts patterns, spacings and clipping at lengths 1 through 9. The full-scale Low512 enumeration runs inside `indexed/indexed.py` using a 97-bit factorial mantissa and outward corrections of −8 and +4 in units of 1/1024. The setup budget uses 165,175 base blocks plus 23 rejection blocks.
- `audit/f_audit.py` checks the Appendix F witnesses and a fixed-threshold enumeration of 6,160 tuples. The resulting minimum volume is 106 MiB in the prescribed class.
- `audit/b_audit.py` recomputes the rational composition bounds from its own parameter table. The two work intervals give a scaled upper bound below 0.875000001 on every row. The driver checks that the output contains all sixteen expected field/profile pairs exactly once. The separate scripts use their own parameter tables. Their numerical outputs are not imported as assumptions by Lean.
