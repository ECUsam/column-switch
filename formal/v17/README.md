# Column Switch in Lean 4

Anonymous CST2 supplement · Revision 17 · Frozen 20 December 2026

Start at `V17Frozen.lean`. All declarations in this guide are relative to `CST2`. For either supported Bear prime, the two-anchor Hybrid experiment satisfies

\[
  \Pr[\mathrm{Result.bad}] < \frac{843751}{10^6}\,\frac{t}{2^{128}},
  \qquad 1 \le t \le 2^{128}.
\]

The event `DualDocket.Result.bad` concerns failure to extract a unique correct packed witness for a checked opening. The output still contains the original submissions. Both entry points use typed messages and an explicit execution model.

| Entry | What Lean checks |
| --- | --- |
| `V17Frozen.paper` | The bound for a classical program with access to an ideal bidirectional permutation, subject to the cell simulation law. |
| `V17Frozen.indexed` | The bound for a matched online execution with an allowance of 122,881 additional setup calls, subject to its allocation law. |
| `V17Register.connections` | Construction of the key correspondence from typed first-read entries and source receipts. |
| `V17Setup.rounded` | The combined setup cost is strictly below \((4127/1000)2^{-160}\), including distance failure and timeout. |
| `V17Cost.sharp` | The sum of six list-event probabilities is at most \(33/2^{163}\). Its inputs are the prime and field-size identities, with field, characteristic and finiteness instances. |

## List experiment

For each physical mother code, `V17Index.projected` bounds excess projected load by \(2^{-164}\). The rank potential controls each fixed collision pattern. Deleting a message and counting the remaining incidences bounds the load from the absence of heavy patterns.

The other two events each cost at most \(2^{-160}\) per code. `V17Line.model` uses disjoint collinear six-element sets and a pair score. `V17Row.model` uses triples and the projected-load penalty. `V17Local.update` obtains one common update for every admissible witness in the current slice. `V17Walk.ordered_bound` sums the resulting inequalities along prefixes ordered by hit count. The finite tape argument in `V17Trim.limit` removes the smoothing parameter without paying for each precision. `V17Walk.uniform` gives one event for all centers and witnesses of a model.

`V17Instances` transfers both model statements to the predicates of `V16Lists`. Summing the six terms gives \(2(2^{-164}+2\cdot2^{-160})=33/2^{163}\). `V17Setup.physical` transfers the bound to the completed word sampler. Each whole input array must be uniform. The two arrays may be correlated. `V17Setup.combined` adds \(2^{-169}+2^{-255}\). The smaller list cost fits the earlier allowance \(13/2^{160}\), so the two `V17Final` entry points retain the V16 conclusion without a score hypothesis.

## Execution boundary

`V17Register.Table` selects a typed request using the first-read state and all coordinates except the current answer. `V17Register.before` proves that changing this answer preserves the state. `V17Turn.prefix_eq` identifies turn tests for equal past histories. `V17Register.recover` derives equality on the entire answer alphabet from receipt data. This accounts for repeated use of a key.

`V17Register.Source` still requires the actual log to supply the right requests, splits, rates and receipts for the checked entries. The caller supplies the machine, codec, tape equivalence, uniform block laws, log counts, online consistency and the relevant simulator law. These are hypotheses about a particular execution. Rust byte parsing, compiled binaries and concrete hash or permutation implementations are outside the proof. `V17Final` remains available for a caller that supplies the lower-level `V16Concrete.connections` directly.

## Reproduction

Use Python 3.11 or later. The first commands check the archived evidence and list dependencies. For fresh builds use Lean 4.36.0 and Git on PATH. Replace `PKGS` with the prebuilt package directory pinned by `versions.json`.

```sh
python -B evidence17.py
python -B verify.py --plan --part v17
python -B verify.py --packages PKGS --part v17-core --jobs 3 --threads 1
python -B verify.py --packages PKGS --part v17 --jobs 3 --threads 1
```

The targets `v17-projection`, `v17-entropy` and `v17-cost` isolate the respective dependencies. Use `all` for the complete project. The 146 upstream sources are described in `ARKLIB_NOTICE.md`.

## Frozen record

Revision 17 adds 59 modules and 228 named theorems or lemmas. The complete project has 722 modules and 3,285 indexed results. All 663 previous project sources match V16 byte for byte. The new modules were re-elaborated in an isolated directory with warnings treated as errors, reusing the earlier dependency interfaces. A separate fresh build covered the 76 project modules of `v17-core` with the pinned external dependencies. A full cold build of the remaining project was outside this check.

`FREEZE.json` records the parent archive digest and the digest of the Lean source tree. `SHA256SUMS` covers all other files. The joint check in `audit/CheckV17.lean` produced `audit/signatures17.txt` and `v17-axioms.log`. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. See `strict17.log` and `cold17.log` for the two build records, and `theorems.tsv` for source locations. The older guides in `history/` document their original revisions.
