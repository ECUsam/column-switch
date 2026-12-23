# P1 and rational-tail algebra in Lean

[`Tail.direct_binding`](TailDirect.lean) proves the distinct-point bound in
*Folding the rational readout*. The Lean parameter $r$ is the paper's $l$.
Fix a monic common
denominator $D$, the numerators $P_i$, weights $y_i,\theta_u$ and a claimed
polynomial $h$ before drawing $\zeta$. Put

$$
d_v=\sum_{u<\mu}\sum_i \theta_u y_i
  [X^{v\mu+u}]\operatorname{quo}(P_i,D).
$$

If $[Y^v]h\ne d_v$ for any $v<H$, at most $H+r-1$ distinct challenges can
pass the linkage and the required joint column equations. Each challenge
may have its own lifts, second response and joint support. The theorem even
allows the column values to vary subject to the common equations. It assumes
$\deg D\le r$, $\deg P_i<H\mu+r$, $\deg h<H$, lifts of degree at most five,
and a second response of degree below $H\mu+5\mu$. The joint support has
at least $H\mu+r+5\mu$ distinct points.

| Profile | $H$ | $\mu$ | $r$ | Required by the lemma | Profile threshold | Max. accepting challenges if wrong |
|---|---:|---:|---:|---:|---:|---:|
| P1, both heads | 32 | 32 | 226 | 1410 | 1523 | 257 |
| v4, standard tail | 32 | 32 | 271 | 1455 | 1837 | 302 |
| v4, large tail | 32 | 32 | 359 | 1543 | 2101 | 390 |

[`Tail.profiles`](TailBinding.lean) checks these threshold inequalities and
challenge counts. A uniform draw from a fixed finite set gives the corresponding
probability bound by dividing the last column by the set size.

## How the proof fits together

1. [RationalLink.lean](RationalLink.lean) turns enough accepted columns into
   a polynomial identity. It also proves uniqueness by cross multiplication.
   It bounds the roots of a residual fixed before the challenge.
2. [TailSections.lean](TailSections.lean) selects the coefficients with indices
   $v\mu+u$. It proves that multiplying by $L(X^\mu)$ acts on each section
   by $L$, and that clearing the denominator before taking sections gives
   the same quotient coefficients as direct long division.
3. [TailBinding.lean](TailBinding.lean) combines the joint column equations,
   the section identity, the degree bounds and the quotient readout.
4. [TailDirect.lean](TailDirect.lean) uses Cayley–Hamilton on multiplication
   by $X^\mu$ modulo $D$ to construct a monic $\Delta$ of degree $\deg D$
   satisfying $D\mid\Delta(X^\mu)$. The proof never divides by
   $\Delta(\zeta)$, including at a root.

## Head and sumcheck

| File | Principal results |
|---|---|
| [SwitchHead.lean](SwitchHead.lean) | `sampled_head` proves the transpose identity for two weighted accumulators with any tap count. It composes prefix and suffix sums, inverse permutation, scatter and sampled weights. Sampling admits repetitions and puncturing. For EAA both precode maps are the identity and the transpose proof is `fun _ _ ↦ rfl`. For Taylor–RAA use `taylor_transpose` with zero-based field indices. |
| [SwitchBatch.lean](SwitchBatch.lean) | `curve_pairing` reconstructs P1's cubic from its two endpoints and two transmitted scalars. `curve_batch` moves the projection across the sampled encoder to obtain the initial sumcheck claim. `end_weight` proves the forward evaluation formula for the terminal weight. |
| [SwitchRound.lean](SwitchRound.lean) | `curve_bound` bounds the number of accepting points for incorrect endpoints at a fixed parent by three. `fold_pairing` and `round_bound` prove the two-scalar quadratic reconstruction and the two-point error bound for one sumcheck round. |

All statements concern finite sums or polynomial equations over a field.
The tail argument starts from the common representation supplied by the
good-multiplier event. Its probability, the head distance and setup
certificates, selection of a parent, the count of full-degree challenges, joint transcript accounting, and the
Rust implementation remain outside these modules. The frozen Hybrid proof
has separate hypotheses and does not supply a security theorem for P1.

## Recheck

Use Lean 4.36.0, Git and Python 3.11 or later. The manifest pins mathlib
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this directory run

```sh
lake exe cache get
python -B verify.py
```

Alternatively, pass `--packages PATH` pointing to an existing directory of
prebuilt packages at the locked Git revisions. `--lean PATH` selects a
specific compiler. The verifier builds the seven proof files and
[Audit.lean](Audit.lean) in a fresh temporary directory, treats warnings as
errors and checks all 42 theorem reports. The allowed axiom set is
`propext`, `Classical.choice` and `Quot.sound`. The saved local run is in
[recheck.txt](recheck.txt). Source digests use LF line endings.
