# Finite parameter certificates

Run from this directory with Python 3.11 or later. Both commands use the standard library only. Keep assertions enabled. The scripts exit with a nonzero status if a check fails.

```sh
python3 -B v4/security.py --all
python3 -B p1/audit.py
```

The two primes are 2013265921 (BabyBear) and 2130706433 (KoalaBear). Each bound applies to one field and profile fixed before oracle access. All six rows below use the 31-bit transport format. The cap includes the commitment, both work receipts and both authentication paths. It excludes the public point, the public value and network framing.

| Paper profile | Head columns | Tail columns | Head draws | Tail draws | Byte cap |
| --- | ---: | ---: | ---: | ---: | ---: |
| v4 Standard | 131072 | 16384 | 72 | 37 | 80901 |
| v4 Lite | 98304 | 16384 | 84 | 37 | 86309 |
| v4 Compact | 131072 | 32768 | 72 | 30 | 77966 |
| v4 Combined | 98304 | 32768 | 84 | 30 | 83374 |
| P1 EAA | 98304 | 16384 | 106 | 34 | 94209 |
| P1 Taylor–RAA | 98304 | 16384 | 138 | 34 | 111041 |

## Two-table extraction and rational profiles

- [independent.py](v4/independent.py) recomputes the eight field and profile rows in [bounds.csv](v4/bounds.csv) with exact rational arithmetic. The repository replay compares the two byte for byte.
- `v4/head_check.py` supplies the finite inputs to [Dao, Kominers and Thaler, Theorem 5.1](https://eprint.iacr.org/2026/2056), the two-anchor charges and the multiproof calculation. The scalar list theorem is an external mathematical input.
- `v4/security.py` checks the extension towers, the profile-specific evaluation domains, multiplier and linkage degrees, individual oracle charges and their composition. It also checks canonical field frames, expected sizes and worst-case wire bounds. The verifier keeps repeated draws in the batch while the multiproof shares their paths.
- `--all` prints eight PASS lines, one per combination of profile and transport width. An additional 32-bit encoding serves as a control. The default invocation selects Standard. The flags `--six` and `--large-tail` select Lite and Compact, respectively. Both flags together select Combined.
- The bound below `0.522 t / 2^128` uses the paper's classical model of a shared ideal compression function and an independent ideal permutation. The measured SHA-256 and sponge implementation does not supply a concrete security reduction.

## Linear-time head encoders and the one-anchor curve

- `p1/direct_eaa.py` and `p1/raa.py` implement the integer interval sums in the setup lemma for the two sixfold heads. Their input is the first forbidden zero count. The corresponding allowed caps are 20799 and 29999. Both sums give at least 147 bits for the setup event, which suffices for the stated 145-bit bound.
- `p1/params.py` supplies the field, scalar list, curve, sampling and wire computations. `p1/audit.py` runs the setup sums and checks both measured profiles against the printed parameters. It checks the gate charges separately over both primes and the final failure bound for every integer budget from 1 to 2^128 by monotonicity. The program ends with `All numerical checks passed.`
- P1 draws distinct indices in each table and uses independent polynomial coefficients. Its analysis assumes an honestly sampled independent setup, an ideal addressed full-node hash and independent streams keyed by complete challenge prefixes. The seeded benchmark and its SHA-256 work gates serve to measure performance. This certificate cannot vouch for the particular seed or transfer the ideal bound to those primitives.

The scripts use integer or rational inequalities for the certificates. Printed decimal values are for inspection. The algebraic arguments and oracle reductions are in the paper. These runs do not verify Rust control flow or establish any new Lean theorem.
