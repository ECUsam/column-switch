# Column Switch formalization

CST2 · Anonymous private manuscript · Revision 7 · 20 December 2026

The proof of Theorem 5.1 is conditional. This revision adds 105 Lean modules with 493 named theorems and lemmas. The project contains 305 modules and 1500 declarations of those two kinds. The 200 source modules from revision 6 are unchanged.

## What the terminal results establish

For a single fixed profile and a budget between 1 and 2^128, the new terminal theorems bound the probability of a completed, authenticated, accepted opening with failed extraction by 0.875020 times the budget divided by 2^128. The probability averages over complete permutations. These statements apply to programs equipped with the indicated records and mathematical premises. The archive does not establish that every execution of the protocol has these records.

| Entry | Derived | Still required |
|---|---|---|
| `RawProfile.paper` | Compilation and evaluation on the same traces, event computed from the ordered log, shared charges | A raw execution, a legal ledger, scripts for the completed good openings, setup data and column maps |
| `FramedProfile.paper` | Trace transport from the preassigned rate blocks | An equal-weight layout with compatible records and the protocol data above |
| `BlockPaper.paper` | Six-layer Block matrix, first setup event and first list bound in either quadratic Bear field | Uniform slope coordinates, 24 tail estimates, record and script data and the actual column maps |
| `GeoPaper.paper` | All support arithmetic and the three setup rates for Swift and Dense16 given local exposures | The local exposure witnesses, agreement of the generated tables with the columns, and the execution premises |

### From a permutation response to the sampler

`StreamFramed.run` assigns an independent 168-byte rate block to every reachable address. `FramedLayout.decoded` reads the terminal context from the assignment and compares ordered tree entries and edges. `StreamGroup.pack` partitions the rate addresses by key. `KeyRefine.refineKeys` uses joint record multiplicities conditional on each complete rate assignment to build a layout preserving all blocks. `KeyRefine.issued` reads them on actual paths. `KeyWords` enumerates squeezes and splits each rate into 42 little-endian 32-bit words or 21 little-endian 64-bit words. `KeySampler.aligned` derives the read witness from observed paths, a successful parse and the frozen test function. This route requires exclusive ownership of all squeezes of that key and a singleton extra coordinate there.

It remains to derive the necessary ledger, record correspondence and tests from the full protocol state transitions, including malformed input, repeated keys, adaptive stops and every completed opening. The uniformity of the raw rate blocks alone does not establish that correspondence. No byte-level verification of the Rust implementation is claimed.

### Setup arithmetic and probability

* `CodeFullRS.baby` and `koala` certify the Fast head over the indicated evaluation subgroups. The statements include recovery and a simultaneous list bound under interleaving.
* `BlockVandermonde.count`, `BlockSeed.bound` and `BlockChain.five` start at 4,096 subgroup points and follow the six layers, reusing the same underlying matrix in the two branches of each step. `BlockInteger.baby` and `koala` are axiom-free kernel computations. `BlockCertified` proves that the chance of a nonzero message having at least 36,930 zero coordinates is below 2^-165. `BlockColumns` constructs indexed generator rows and proves a list size below 2,455 at 98,424 hits outside this event. `BlockEvents` allows the remaining exceptions to depend on the entire execution.
* `GeoChoose.price` bounds a binomial coefficient by one term of a weighted binomial expansion. `GeoStep.propagate` squares a geometric majorant and proves its recurrence using natural numbers. `GeoSmall` handles four small supports in each field. `GeoTables` proves the nine full support ranges, with 5,834 support positions per field. `GeoSetup` constructs all arithmetic fields of `SetupExposure.Proof`. The local moment, witness multiplicity, dimension, exposure and change-of-distribution arguments still have to be instantiated from the concrete sources of randomness. The change of measure for a diagonal seed applies to the aggregate over messages.
* `TailInputs.simultaneous` needs the entropy, collision and classification hypotheses for the actual tails. `GoldRows.p79` needs the zero and triple-score controls for its own generator. The proof of the corresponding setup probabilities is incomplete.

## Replay of revision 7

Use Lean 4.36.0 and the precompiled dependencies pinned by `versions.json`. The packages argument denotes the parent of mathlib and its dependencies.

```sh
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part theorem --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part proof --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
python -B numeric7/replay.py
```

The additional selections are `transfer`, `lists`, `moments`, `tensor`, `finite` and `original`. Inspect `signatures.txt` for the assumptions and `theorems.tsv` for the source lines and axiom reports. All new modules passed strict individual compilation and a joint import audit. The finite selection was rebuilt in a fresh directory (11 modules, 71 declarations). A fresh build of the entire project was not run for this release.

The 21 original numerical scripts in `numeric7` match the manuscript archive byte for byte. Their independent replay covers ten commands and sixteen profile/field combinations across nine profiles. The numerical scripts supply no axioms to Lean. The specific Block and tensor inequalities described above have separate kernel proofs.

## Earlier results and reproduction notes

The following sections describe the earlier layers. The current scope is given above.

## Finite streams and algebraic completeness

Start with `AdaptiveExtraction.extract` and `CausalBinding.no_extra_charge`. The first theorem bounds the probability of a failed extraction or an authenticated read inconsistent with the frozen table, for any declared opening in one finite experiment. The second transfers the bound to inconsistent pairs with a common pinned header. Compare the exact types in `signatures.txt` and the axiom reports in `theorems.tsv`.

| Lean entry in CST2 | Result and required interface |
|---|---|
| `HonestRows.tensor_complete`, `HonestRun.completeness` | Algebraic checks for the honest schedule, including new weights, encoded rows and terminal checks. Packets and authenticated contractions are mathematical data. |
| `ReverseThree.three`, `ReverseEnd.terminal` | Reverse three folds on the exact same support, recover the locked coefficient, undo sampling and the last ordinary rounds. |
| `ProtocolPath.reverse`, `PathEvents.all` | Induct over terminal disclosure and three-fold steps. The indexed tests describe exactly the excluded events. The program uses mathematical choice for linear solves. |
| `PathOpening.deterministic`, `FinishHead.Opening.common` | Unique head matrix and public read, either native or packed, under the frozen list and clean draw conditions. |
| `TreeCount.registered`, `TreeHistory.ordered` | Registration-time reads and the expected cost of ordered tree targets under pre-answer causality. |
| `TapeFees.switchFee`, `FreshLedger.unknown_key` | Transfer the five switch charges to a fresh coordinate. Separate a guessed digest from the distinct unread post-key. |
| `AdaptiveExtraction.ledger`, `AdaptiveExtraction.extract` | Construct the gate log on the exact union of tests per slot. Its input is a finite adaptive machine, a path and local single-coordinate certificates. |
| `RootBinding.common`, `CausalBinding.simultaneous` | The same root, decoded visible table, code, threshold, anchor and scalar give a common parent despite different enumerations. Pinning covers the full visible table. |
| `WorkNumbers.checked`, `WorkNumbers.main`, `WorkNumbers.sharper` | Nine kernel-checked profiles. The two-interval calculation gives loss below 0.875000001 times t divided by 2^128 under the stated budget, with 1 ≤ t ≤ 2^128. |

## Appendix A

Start with `CST2.VerifiedAppendix.appendixA` in `VerifiedAppendix.lean`. It proves all three entry estimates, the adaptive prefix bound and the five conditional charges on one finite product space. This statement discharges both the direction bound and the numerical initial condition for every listed tuple. For other tuples, `CST2.AppendixA.closed` accepts a proof of the initial inequality.

| Entry point in CST2 | Statement |
|---|---|
| `TwoRanks.lemmaA1` and `TwoRanks.sharpened` | Two rank estimates and the improved prefactor. |
| `DirectionPivots.ordered_pivots` and `DirectionWeights.weights` | Decreasing rightmost pivots and common positive integer weights with a distinct pure leading power in each row. |
| `Direction.product` | Interpolation and weighted reduction bound any finite solution set in a square slice by the product of the leading exponents. |
| `Direction.sharp` and `Direction.lemmaA2` | Averaging the slices gives ((m+1)/Q)^r and implies the original direction premise over a finite field. |
| `EntryClosed.original` and `EntryClosed.entry` | Three entry bounds with the original product and the sharper power respectively. Both supply the direction theorem internally. |
| `DirectionCompare.initial_le` and `DirectionCompare.transfer` | Monotonicity of the initial potential and transfer of existing caps. |
| `FoldRecovery.recover` | Recovery on the exact support, including the first cubic coefficient, outside the discarded challenge set for each legal reply. |
| `CubicLock.bound`, `Batch28.sampled` and `FiveKeys.five` | The cubic collision estimate, old sampling and batching, and all five local charges. |
| `CertCheck.checked` and `CertSound.initial` | Kernel reduction of finite integer predicates and the implication for the rational initial potential under either rank sieve. |

The tuple list has 37 distinct inputs covering 52 field, profile and tail combinations. The kernel checks 27,546 eligible intermediate terms and 111 endpoints. After scaling by 2^(129(i+1)), each intermediate term is bounded by 1/8192 and each endpoint by 13/8. The rank cap 38 gives a total of at most 15/8 per fold in these units. The rescaled products of the prefix charges are at least 6. This proves the strict initial inequality without using the decimal comparison.

The table inputs retain joint injectivity and a masked list bound on ordered pairs. Diagonal embedding gives the single-row cap. The linear equivalences split the direction into halves. The update is affine in the shared seed. `AffineBatch.propagate` proves this shape for linear combinations indexed by query occurrences. Each subsequent reply may use the preceding draws. Earlier endpoints deactivate later fits. The listed inputs have m = 8k and R equal to 27 or 34. Inspect `FoldStage.Table`, `FoldRule.rule` and `signatures.txt` for the quantifiers and the exact experiment.

`lean-check.log` combines the earlier verified groups with strict individual builds of the 27 new modules and a joint import audit of their 97 declarations. `a2-replay.log` records an independent clean rebuild of 14 modules. `compare.log` and `direction-compare.log` record the two comparisons of 222 reduced fractions each. `direction.csv` keeps both rank sieves and both direction factors. Decimal bounds are rounded upward. The comparisons provide no premise of the kernel proof.

The English supplement in `CST2_Appendix_A.tex` compiles with pdflatex. `A2_replacement.tex` replaces only the proof of Lemma A.2 in the manuscript. It keeps the original product definition of F_r for downstream references. The supplement uses F_r for the sharper power. The Chinese roadmap describes the same interfaces.

## Section 4 declarations

| Paper | Lean entry point | Conclusion |
|---|---|---|
| Theorem 4.4 | `CST2.Early.theorem44` | Degree at most three is blind on equal halves. A quartic reader separates exactly when it has the stated form on the degree-four space, with nonzero cubic coefficient. Includes the seeded pair bound. |
| Protocol readout | `CST2.Early.third_seeded`, `CST2.Early.seeded_list` | Pair bound for the cubic coefficient and the unordered-pair bound for any fixed list. |
| Lemma 4.2 | `CST2.Head.lemma42`, `CST2.Head.exists_anchor` | One event controls all parents and all response points at once. Existence follows when the bound is below one. |
| Corollary 4.3 | `CST2.Head.corollary43`, `CST2.Head.lift_all` | Bound on the actual failures over projection vectors and batching coefficients. Outside this event all passing candidates have a witness on the exact support. |
| Cross-opening uniqueness | `CST2.Head.unique_openings` | Two passing openings outside their bad sets, with the same frozen table, seed and scalar, have a unique common parent. |
| Adaptive declarations | `CST2.Head.adaptive_anchor` | The declarations may depend on the seed. The joint bad-event probability is at most the sum of the two Section 4.1 bounds. |
| Eight head profiles | `CST2.Head.certified_head`, `CST2.Profiles.babyFast` and seven siblings | Explicit integer budget gives existence and a bound of 0.652 times 2⁻¹²⁸ for one two-stage experiment, conditional on the field sizes and scalar list assumptions. |

For quick inspection after building, open a file in the project with the following contents.

```lean
import VerifiedAppendix
import TwoRanks
import AdaptivePrefixes
import HeadBound
import Separation

#check CST2.Direction.sharp
#check CST2.Direction.lemmaA2
#check CST2.VerifiedAppendix.appendixA
#check CST2.TwoRanks.lemmaA1
#check CST2.TwoRanks.sharpened
#check CST2.Adaptive.appendixA4
#check CST2.Early.theorem44
#check CST2.Head.lemma42
#check CST2.Head.corollary43
#check CST2.Head.unique_openings
#check CST2.Head.adaptive_anchor
#check CST2.Head.certified_head
```

The file `signatures.txt` records Lean's display of the central definitions and theorem types. `theorems.tsv` lists all theorem names, source lines and axiom dependencies. `SHA256SUMS` covers the other files in the archive.

## Verification

Use --part direction for the direction theorem and sampling, --part fitting for A.3 and its prerequisites, --part appendix for all Appendix A modules, --part ranks-prefix for the previous A.1 and A.4 group, or --part section4 for Section 4. The tested environment uses Lean 4.36.0 and Python 3.12. The exact mathlib revision is in `lakefile.toml`. `versions.json` pins all nine dependency checkouts including mathlib. The archive omits compiled files and the dependency cache.

With a prebuilt matching Lake dependency cache, run these commands in the extracted project.

```text
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
python -B check_profiles.py
python -B check_prefix.py
python -B check_direction.py
```

`PATH_TO_LAKE_PACKAGES` contains `mathlib` and the other eight repositories. The verifier checks the git HEAD of each dependency. It copies the Lean sources to an empty temporary directory, appends any missing `#print axioms` requests there, and checks local modules in dependency order with warnings treated as errors. Each digest in `lean-check.log` covers the uninstrumented source. Reports may use only `propext`, `Classical.choice` and `Quot.sound`. The verifier includes the private lemma and three attributed theorems in the original file. Reduce `--jobs` and `--threads` on a machine with little memory. An initialized compatible Lake workspace can use `lake env python -B verify.py` instead. Only the explicit packages mode checks every dependency revision.

`check_profiles.py` recomputes the eight ratios independently with rational arithmetic. With `--paper PATH_TO_COLUMN_SWITCH_REVISED_ZIP` it additionally reads the parameter tuples, m and the two prime moduli from `audit/anchor_audit.py` in the paper archive using Python's syntax tree. It does not execute the archived script. Decimal columns in `profiles.csv` are rounded upward separately. `Profiles.lean` verifies the integer inequalities using kernel reduction. `HeadBound.lean` applies them to the event from `Adaptive.lean`.

## How to read the assumptions

The scalar list bound is an input for the visible columns. A certificate for a full table restricts by `CST2.list_restrict`. The chart gives a bijection between coordinate vectors and linear observations. Use `CST2.Coordinates.query` to supply any weight vector and any asserted value. One non-anchor term can have fixed coefficient one. Use `CST2.Lift.emptyQuery` for that term if every coefficient is random. The designated anchor coefficient is always sampled.

`CST2.Early.WeaklySeparates` asks that every distinct pair be separated on some draw. `CST2.Early.separating_iff` equates existence of such a finite distribution with existence of one attaining the 1/Q bound. The two distributions can differ. The economical seeded family has its own (M+1)/Q guarantee. This pair bound is strictly below one when M+1 < Q. The half-length is positive.

These proofs concern the finite experiments. They take the frozen table and valid code hypotheses as inputs. The finite tree-log lemmas cover Merkle freezing. The finite online coupling is covered. Global execution refinement, concrete list certificates and correspondence to Rust remain open. No duplication of the one-experiment bound across an adaptive transcript is implicit.
