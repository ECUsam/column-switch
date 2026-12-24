# Proof map for Theorem 5.1

[Reader’s edition](../../paper/Rational_Switch.pdf) · [Final statement](PaperExperiment.lean) · [Audit list](Audit.lean) · [Recorded axiom reports](axioms.txt)

Start at `RationalSwitch.Paper.experiment` and include the section variables above the declaration. For a finite adaptive program, Lean bounds **the mean of a failure indicator plus a permutation charge**. The indicator covers a stop, a bad transcript or an accepted opening for which offline extraction fails. The charge accounts for distinct permutation edges. Keeping it inside the expectation allows the number of fresh edges to depend on the execution.

The scalar list bound enters as `CST2.ListBound`. The paper supplies the interpretation of the addresses, generator rows, extension coordinates, packing and evaluation grid. The two auxiliary results `Realized.theorem51` and `Paper.theorem51` cover particular permutation plans. Use `Paper.experiment` for the independent streams and offline readout in the main theorem.

## From a projection to one matrix

| Paper | What to check | Lean declarations |
| --- | --- | --- |
| Theorem 4.1 | Count exact agreement sets by the dimension of the failed relations. Lift a zero-dimensional residual on the entire set. | [Projection](Projection.lean) · `CST2.weighted`, `CST2.extension`, `CST2.exact_lift` |
| Lemma 4.2(i) | One anchor separates the parents and bounds the number of directions through every possible response. | [Lemma42](Lemma42.lean) · `CST2.Head.lemma42` |
| Lemma 4.2(ii) | Two independent anchors give the squared incidence bound for a pair of responses. | [MotherAnchor](MotherAnchor.lean) · `square` and [MotherTable](MotherTable.lean) · `CST2.MotherTable.two_anchors` |
| Corollary 4.3 | Charge the exceptional draws and lift all surviving claims. | [Corollary43](Corollary43.lean) · `CST2.Head.corollary43`, `CST2.Head.lift_all` |
| Two-anchor application | Use both responses and prove uniqueness across openings. | [MotherSample](MotherSample.lean) · `coverBoth` and [MotherProjection](MotherProjection.lean) · `projection`, `unique_openings` |
| Head readout | Interpolate on a full-rank subset and check the projection and the four contractions. | [HeadExtract](HeadExtract.lean) · `CST2.HeadExtract.interpolate` and [WireHead](WireHead.lean) · `RationalSwitch.Wire.lift` |

The paper assumes that every nonzero codeword has fewer than $T$ zeros. For the deployed profiles the Lean proof derives full rank on any $T$ rows from the scalar list bound and $L<q$. This distinction matters when applying §4 to other codes.

The main theorem uses the direct two-anchor argument. The comparison in §4.2 of the [paper](../../paper/Rational_Switch.pdf) replaces only the rank-one incidence term in its BEEP variant. The DKT and BEEP comparisons are separate paper arguments. [Recompute the four numerical bounds](../../benchmarks/compare.py) with `python3 -B benchmarks/compare.py` from the repository root.

## From a first reply to the extraction bound

| Step | Source and entry points |
| --- | --- |
| Quantify over all first replies on the good multiplier event. | [GoodRS](GoodRS.lean) · `rs_all_first_replies` |
| Obtain a common denominator and prove the polynomial quotient is unique, including at poles. | [GoodCommon](GoodCommon.lean) · `common_denominator` and [GoodUnique](GoodUnique.lean) · `quotient_unique` |
| Bind the second reply to the folded message. | [TailDirect](TailDirect.lean) · `ColumnSwitch.Tail.direct_binding` |
| Read authenticated columns from the earliest registered page. Match decoded and typed tests outside charged stops. | [SnapshotCanonical](SnapshotCanonical.lean), [SnapshotPayload](SnapshotPayload.lean), [SnapshotPublic](SnapshotPublic.lean) · `publicAccepted_iff`, [PaperTruth](PaperTruth.lean) · `accepts`, `same` |
| Realize a stream draw by a bijection, including exhaustion. Recover the common prefix for qualifying openings at a fixed address. | [StreamSplit](StreamSplit.lean) · `split_prefix`, [StreamRoute](StreamRoute.lean), [DeferredLog](DeferredLog.lean) · `recover_log`, [DeferredFibre](DeferredFibre.lean) |
| Combine insufficient support, missing representation, failed readout and inconsistent parents in one failure event. | [PaperReady](PaperReady.lean) · `readyReserve` and [PaperTransfer](PaperTransfer.lean) · `transfer` |
| Show that every normalized solution gives the same vector. Include failure of the offline procedure in the final bound. | [PaperReadout](PaperReadout.lean) · `allSolutions`, `deterministic` and [PaperExperiment](PaperExperiment.lean) · `experiment` |

## Reading the experiment

Fix the adversary’s coins and independent simulator coins for capacities and unreachable states. The decision tree has one independent label per address. The simulator privately loads a stream at first access. Each distinct permutation edge costs one entry, and a cache hit in either direction costs zero. The coupling charge is spent once.

Use the fixed public seed, generator rows, field, tower coordinates, evaluation grid, row order and interpolation rule from Sections 3 and 5. Choose the slot type `O` large enough for all completed openings of the finite execution. The commitment index is the root and both evaluations. The selection of earlier keys is by protocol prefix, regardless of actual first-read time. Use the following values of `Paper.Addresses.route`.

| Last tag and context | Stage in Lean | Draw |
| --- | --- | --- |
| 1, anchor domain | anchor | Two points, each split into 5 and 14 coordinates |
| 21 | projection | 32 coordinates and four weights |
| 5 | multiplier | The ordered prime-field pairs used for power multipliers |
| 9 following 26 | head | Head indices and independent weights |
| 11 before the residual polynomial | first j | Challenge j for j from 0 through 8 |
| 8 | link | A full-degree extension point |
| 9 following 27 | tail | Tail indices shared by both checks |
| 11 after the second receipt | last j | Challenge j for j from 0 through 4 |

Tags 26 and 27 are gate addresses. They and the work finals are read through the receipt interface. Give auxiliary non-draw addresses route `none`. If the simulated experiment queries extra blocks of an unused or gate stream, their independent rate coins may be fixed with the other non-draw coins. They still use one permutation address per fresh edge. A post address is indexed by the entire gate prefix and receipt, even if no validation has occurred. If a prefix does not decode, it cannot by itself authorize a completed opening.

## Scope of the check

The full manuscript constructs a canonical finite program. Every accepting paper verification must give an accepting decoded packet with the same commitment, tables, point and value. The equivalence proved in Lean is between the decoded and typed tests off the charged stops. Byte framing, multiproof expansion, the full permutation coupling, instantiation of the algebraic data and the passage to unbounded time remain paper arguments. Rust refinement, concrete hash security and the P1 comparison are outside this theorem.

## Rebuild

Run from the repository root with Python 3.12, Git and elan. [Lean 4.36.0](lean-toolchain) and [the mathlib revision](lake-manifest.json) are pinned. The first command downloads compiled dependencies.

```sh
(cd formal/rational && lake exe cache get)
python3 -B reproduce.py --lean
```

There are 176 proof modules plus [Audit.lean](Audit.lean). The [replay](../../reproduce.py) checks all 736 names in order and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The default run reads the archived reports. The `--lean` option also builds the audit and checks fresh output.
