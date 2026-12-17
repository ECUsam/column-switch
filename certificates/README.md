# Numerical certificates

See the [indexed setup study](../docs/indexed.md) for the newer profiles and reproduction commands. The results below concern the earlier full-column format.

Run from the repository root with Python 3.10 or later and assertions enabled.
The checker uses only the standard library and does not read a benchmark log.

```sh
python -B certificates/check.py
```

All comparisons use integers or rational numbers. Floating-point conversion
is confined to printed summaries. The run ends with `PASS` if every assertion
holds. An optimized Python interpreter (`-O` or `-OO`) is rejected.

## Checked bounds

The two 79-draw profiles use 32 head rows, three eight-row tails, a cubic extension of
the Goldilocks field and the draw schedule (79, 55, 28, 19). The first-table
agreement threshold is 99,514 of 262,144 columns.

| Encoder | Zero count at most | List size | Head setup failure at most |
|---|---:|---:|---:|
| p79, 32-dimensional base and ten paired layers | 37,785 | < 220,000 | 10 × 2⁻¹⁴⁷ |
| low512, degree-six double accumulator and six paired layers | 37,702 | ≤ 823 | 2⁻¹⁶⁸ + 2⁻¹⁴⁷ |

* `heads.py` checks the paired-code moment bounds, the last-layer triple
  score and its separating inequality. For low512 it subdivides integer
  ranges of support and reset counts into 455,471 visited boxes and bounds
  every type by 2⁻²²⁵. A union bound and six layers yield the listed zero
  count. A second-moment list bound suffices for low512.
* `check.py` checks the field constants, the three mother codes, the entropy
  and cluster inequalities, and the projected-support, anchor and three-fold
  witness bounds. It recomputes all four gate thresholds and the joint cost
  at a query budget of 2¹²⁸. It takes the larger of the two head setup
  bounds, adds 24 × 2⁻¹⁶⁰ for the tails and uses the common conservative list
  bound of 220,000. The resulting scaled coefficient is below 0.875020 for
  either profile chosen in advance.

The checker also verifies Short78 with the same dense base and 78 first draws. It changes the first work threshold to 30694920175042. Its expected size is 95.314467 KiB and the expected search count is 988,047.10.

For either 79-draw profile the ideal expectation is 95.857314561 KiB for commitment and opening together.
This includes 4,072 fixed bytes and counts authentication siblings after
deduplicating indices. The four uncapped geometric searches take an expected
615,223.499991 trials in total. These expectations use independent uniform
draws and are separate from elapsed-time measurements.

## Scope

These computations check the numerical inequalities in the paper, assuming
its mathematical lemmas and independence model. They do not verify the
lemmas mechanically, certify any particular public seed, establish security
of a concrete hash function, or combine multiple profiles in one theorem.
The Rust tests exercise the protocol implementation separately.
