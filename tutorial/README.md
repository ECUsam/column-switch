# Column Switch · One opening by hand

> [!IMPORTANT]
> **Predominantly AI-generated work**  
> The paper describes how AI was used on page 21.

How can a prover answer part of a question before the verifier has chosen which columns to read?

[Read the illustrated guide](Column_Switch_Illustrated.pdf) alongside one worked example over the field of 23 elements. The first table has twenty columns. The next has five, with a different encoder. We follow the message across that change and recover the original matrix from two partial snapshots.

## Try one change

Use Python 3.10 or newer. We tested with Python 3.12. The walkthrough and tests use the standard library. In the directory containing this file, run

```sh
python run.py --compare
```

The two runs change only the last draw from the old table. Both use the same witness, seed and fold challenges. Predict which coefficients can change before reading across the table.

| Old draws | g₀ | g₁ | g₂ | g₃ | g₄ | Terminal pair | Original matrix recovered |
|---|---:|---:|---:|---:|---:|---|---|
| 16, 2, 16 | 6 | 21 | 2 | **12** | **20** | (5, 2) | Yes |
| 16, 2, 3 | 10 | 10 | 11 | **12** | **20** | (5, 2) | Yes |

The update pairs two affine functions of the next fold challenge. Their product has degree at most two. The prover can therefore send g₃ before the draw and use the same value in the equation afterwards. Why send g₃ when g₄ also stays fixed? Look at the equal-halves example on page 5.

```sh
python run.py
python -m unittest -v
```

On Windows, `py -3.12` can replace `python`. The last lesson should end with `recovered X = True`. The complete reference run is in [expected.txt](expected.txt).

## Five short lessons

Each file runs on its own. Use the lesson number to follow the output of `run.py`.

| Lesson | Read or run | Guide | Check for yourself | Hybrid Rev3 |
|---|---|---|---|---|
| 1 | [projection.py](projection.py) | 1–3 | Count 45 qualifying projections among 529. Why does the support mass have numerator 47? | Introduction, §4.1 |
| 2 | [anchors.py](anchors.py) | 4 | Distinguish the two scalar anchors from the two vector replies. Follow one fixed triple of lines. | Lemma 4.2, §5.1 |
| 3 | [early_read.py](early_read.py) | 5 | Read `lock(x, H)`. It needs no sample indices or weights. | Theorem 4.4 |
| 4 | [switch.py](switch.py) | 6 | Follow the repeated draw through a quartic and two quadratics, then the separate terminal check. | §5.1 |
| 5 | [extract.py](extract.py) | 7 | Recover the first pair from full columns 0 and 1. Check all four matching columns. | §5.3, Appendix A |

[example.py](example.py) contains the matrix and fixed challenges. [field.py](field.py) contains the arithmetic and the two code generators. All positions start at zero. A message matrix is a tuple of rows. A table is a tuple of **columns**. Polynomials list coefficients from constant to highest degree.

## Read one transcript in both directions

From the same directory, try the following in a Python shell.

```python
from example import X
from switch import prove, verify
from extract import extract

public, head, tail, proof = prove(X)
trace = verify(public, proof, head.__getitem__, tail.__getitem__)
print(proof.early, proof.terminal)             # 12 (5, 2)
print([entry[-1] for entry in trace])         # [12, 4, 13, 16]

# Omit two unsampled columns. None denotes an absent column.
head = (None,) + head[1:]
tail = tail[:3] + (None,) + tail[4:]
rows, old_matches, new_matches = extract(public, proof, head, tail)
print(len(old_matches), new_matches)          # 19 (0, 1, 2, 4)
print(rows == X)                              # True
```

The verifier has read callbacks. It requests each distinct sampled column once and counts duplicates in the equation. The extractor receives the snapshots, scans all present columns and solves on the entire matching set. It receives no witness. Its input contains more information than the terminal pair.

## How far the example goes

- **Projection.** The warm-up uses abstract sets. The census changes two columns locally. The opening uses the clean matrix. In the census, 47/529 sums annihilation weights and 45/529 counts projections with at least 19 matches.
- **Anchors.** The incidence sketch uses a separate fixed triple. The two anchor points in the example were picked to show a hit and a miss. The probability calculation ranges over independently sampled points for that same triple.
- **Protocol.** One unpacked switch over a small prime field makes all arithmetic visible. The tape fixes the order for replay and exposes the choices. It provides no challenge unpredictability. The example omits Merkle authentication, transcript hashing, work search, setup, row packing and serialization.
- **Recovery.** The linear solve checks whether a lift exists. The probability argument for existence, the list bounds and the real oracle model are in the paper. The tests exercise functional identities and illustrative failures. They confer no security guarantee.

Page 8 gives the full-scale Rust measurements from Hybrid Rev3, Table 4. Running this example does not reproduce those timings.

## Optional PDF build

The ready-to-read PDF is included. To rebuild it separately, install a TeX Live distribution with pdfLaTeX, NewTX, TeX Gyre, Inconsolata, Microtype, Geometry, TikZ and Booktabs. The build also uses `pypdf` and `reportlab`. Tested versions appear in [the builder](guide/make_guide.py). Running `python guide/make_guide.py` replaces the PDF in this directory. The [LaTeX source](guide/guide.tex) includes all diagrams.
