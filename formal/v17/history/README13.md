# Column Switch in Lean 4

Anonymous CST2 supplement, revision 13, 20 December 2026.

This revision adds 9 modules and 68 named results. The full index contains 537 modules and 2513 named theorems and lemmas. The 528 earlier Lean sources are byte-identical to revision 12.

## Reproduce Appendix D

With Lean 4.36.0, Python 3.11 or newer and the prebuilt packages pinned in `versions.json`, replace PKGS by their parent directory.

    python -B verify.py --packages PKGS --part mother --jobs 3 --threads 1

`cold13.log` records a fresh build of this complete dependency closure with warnings as errors, covering 29 modules and 169 results. Earlier evidence is retained for unchanged sources outside the closure. The full audit uses only subsets of `propext`, `Classical.choice` and `Quot.sound`. See `theorems.tsv`, `signatures.txt`, `lean-check.log` and `SHA256SUMS`.

## What is proved

- `CST2.MotherRoot.primitive` establishes the deterministic zero cap for nonzero messages on a multiplicative subgroup. `MotherAdjoint.loop_pairing` proves the transpose identity for an actual scatter-add loop with repeated queries and taps. `first_coordinates` and `stride16` justify truncation after a forward transform and the compact root lookup.
- `MotherTable.two_anchors` combines a product experiment for each fixed witness with the incidence bound on a frozen table. `MotherProjection.projection` keeps the original projection charge. `unique_openings` proves cross-opening uniqueness with both scalar checks.
- `MotherJoint.certified` composes the two events allowing seed-dependent responses before fresh projection and batching. `MotherJoint.six` checks the exact fractions for both primes and all three DKT tuples at m = 2^40. The scaled joint probability is below 0.000170 given the list and field hypotheses. `MotherBudget.all_six` also checks the separate terms and explains why m = n+1 fails the numerical test.
- `MotherWire.wire_max` proves the extremum in the combinatorial model of tree queries. `worst_bytes` checks the integer ceilings including the commitment.

These statements assume the required list bounds. They do not supply the external DKT proof, the whole mixed-code entropy calculation, a reduction for the raw compression tree, or Rust correspondence. The earlier typed single-anchor result has its own scope below. The full prior README is archived in `history/README12.md`.

## Revision 12 and the single-anchor model

The previous development studies a typed controller with prefix-dependent queries and multiple reported openings.

## Statement and scope

Fix a typed question dictionary, a decoding rule for opening identifiers, and functions from histories to the next question and to the proposed items. The functions are chosen before execution. Their outputs may depend on all earlier replies. For the specified ideal experiment and local data, with \(1\le t\le 2^{128}\) and \(a+b\le t\), the conclusion is

\[
 \Pr_{\mathrm{perm}}[
   \exists i\in\mathsf{file},\;
   \mathsf{seedOK}_i \land \mathsf{authenticated}_i
   \land \mathsf{accept}_i\land \neg\mathsf{success}_i]
 < \frac{875020}{1000000}\frac{t}{2^{128}}.
\]

The event quantifies over the whole reported file in one execution. It uses the original seed parser, archive, supplementary paths, acceptance and extraction predicates. No enumeration factor for the possible histories occurs in the bound.

| Entry point in namespace `CST2` | Scope |
|---|---|
| `OnlineBound.unfiltered` | The original policy output, assuming the purely syntactic rule `OnlineFile.conform` at every history. |
| `OnlineBound.cumulative` | The file that retains proposals from every step of such a policy. |
| `OnlineBound.bound` | An arbitrary proposer with a checked cumulative file. Only items supported at proposal time enter the event. |
| `OnlineFile.transparent` | A conforming policy gives exactly the same cumulative controller with or without the check. |
| `OnlineBear.writes`, `OnlineBear.bound` | An instantiated selector over a family of packed Swift or Dense16 openings. Both the insertion obligation and the syntactic rule are derived. |

## Proof structure

A question fixes its address and parser before the answer. An observation records the question index and the reply, including an exhausted draw. `OnlineRun.invariant` relates observable histories to the actual first-visit book on every reachable prefix, including repeats and stops. The first visit determines the available test. A later question at the same address cannot replace its decoder or generate a fresh receipt. A post-gate item also requires the corresponding challenge, work digest and threshold check.

`OnlineWrites.at_prefix` reconstructs the original opening at the time of insertion. The local syntax rule tests only equality of observations to the demanded rows. It contains no acceptance, extraction or probability predicate. `OnlineTimeline.actual` characterizes membership in the returned file by an actual clock time at which the identifier was proposed and matched. A later reply cannot repair a past submission. The item can be proposed again.

`PrefixStable.through` and `OnlineTimeline.stable` show that equality of tapes on exactly the keys read by the first run suffices for the same earlier states, books, choices and outputs. `OnlineBranch.diverge` exhibits different next addresses when two feasible first replies select different permitted questions. `OnlineEmbed.marker` recovers the revision 11 success marker on the same tape for distinct-key scripts, including failure and cutoff cases.

## Family interpreter

At depth \(j\), the selector can inspect the previous \(j\) observations. It chooses a compatible script and strips the expected answer from the next question. The policy proposes identifiers, and the interpreter files only completed, matching scripts. The selector and membership tests are mathematical functions defined using classical choice.

`OnlineBear.survives` is a separate conditional liveness theorem. Whenever compatible candidates agree on the next question, the three work inputs of the designated opening are distinct, its comparisons hold on the tape, the budget covers its 29 instructions and their costs, and the policy proposes the opening at completion, the returned file contains it. The theorem does not assert that every opening is feasible. `OnlineFork.causal` gives a sufficient static criterion. Different next questions require an earlier incompatible pair of precise claims at the same address. Raw frame predicates may overlap. `OnlineFork.two` proves this criterion's intended branching behavior for a two-question family. Neither agreement on future questions nor liveness is assumed by the probability bound.

The concrete family keeps the two Bear fields, Swift and Dense16, the 5+14 layout, 22 typed draws, one setup read, three gate challenges and three work lookups. The instruction count is separate from the permutation budget. The family retains local list, anchor, star-query, stage and degree requirements, sampler and label data and passing receipts for declared items. The tree plan and leaf decoding remain parameters. Four-table Fast is outside this instance.

## Remaining boundary

These theorems formalize adaptive selection within a typed finite-stream model. A simulation of every byte-level interleaving allowed by the paper's Theorem 5.1 is outside this result. The general syntax allows adaptive addresses and repeated queries. The Bear instance keeps the earlier fixed label space and charges repeated controller instructions. General nonce search, bad-anchor paths, equivalence of distinct-input budgets and unrestricted interleavings, and the Rust byte-level implementation still require separate justification.

## Reproduction

Use Python 3.11 or newer, Lean 4.36.0 and prebuilt packages pinned in `versions.json`. Replace `PATH_TO_LAKE_PACKAGES` with the Lake packages directory.

```sh
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part online --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part theorem --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
```

The `online` group covers this revision and its dependencies. The `writes` group retains the fixed replay. Select `revision11` for the previous theorem group. On small machines add `--jobs 2 --threads 1`.

All new modules were rebuilt from source in isolation with warnings treated as errors, using the compiled revision 11 dependencies. Prior modules were not all rebuilt from scratch. A joint import checked the signatures and axiom reports. Only subsets of `propext`, `Classical.choice` and `Quot.sound` occur. See `cold12.log`, `signatures.txt`, `theorems.tsv`, `lean-check.log` and `SHA256SUMS`. The independent exact-rational comparisons passed for 295 profile values and 222 values for each of two fold bounds. See `compare12.log`. Previous notes are in `history/README11.md` and `history/Revision11.md`.
