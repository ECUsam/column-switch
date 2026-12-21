# Column Switch in Lean 4

CST2 · Private manuscript · Revision 9 · 20 December 2026

This revision adds 49 modules and 209 named results. The package now contains 425 Lean modules and 2006 theorems and lemmas. All 376 previous Lean files are unchanged. All declaration names below have prefix `CST2.`.

## Entry points

Read `BearRun.paper` and `BearAgreement.paper` first. For one fixed setup key, one of Swift or Dense16, a field of characteristic \(p\) and size \(p^2\) for \(p\) in \(\{2013265921,2130706433\}\), and \(1\le t\le2^{128}\), the first theorem proves a strict upper bound of \(0.875020\,t/2^{128}\) on the permutation probability of `OpeningEvent.event` under the stated local premises.

A failure requires a successful setup parse, a real index in the finite return file, a decoded packet, valid authentication and decoding of every visible head row and every additional request, acceptance, and failure of extraction. `OpeningEvent.exact_event` proves equivalence to the Boolean event used by the earlier reduction. `OpeningFile.Index` carries only successful indices. The reader needs no default transcript.

The second theorem bounds the complement of simultaneous extraction and conditional agreement. Two accepted openings using different subsets of a common tree and root, the same setup, anchor and value have the same extracted output if the tree freeze is sound and the anchor is valid for the complete frozen table. Local extraction failures remain counted regardless of these extra conditions. `BearAgreement.exact_event` proves the equivalence. `HeadFrozenFee.anchor` concerns a fixed table and a fresh uniform anchor.

## Construction

* `AuditTrace.exactLog` proves the recorded graph is exact on all return paths. `AuditErase.joint_failed` preserves the probabilities of earlier tests that ignore the extra graph. `ReadGraph.correct` characterizes successful deterministic parsing by the presence of precisely the needed prefix on a legal graph.
* `ReadGraphFramesExact.realization` constructs a feasible forward-query example that absorbs a padded key once and squeezes a fixed number of additional blocks. Its returned option agrees with the parser even on unfinished samples. The graph parser stops consulting words once it has an answer. The example program preallocates the block count.
* `OpeningRun.columns` uses one setup for all successful openings. `HeadRead` reads generator coordinates by physical row and high-bit-first column index. A width of 14 spans all 16,384 coordinates. `HeadAuth` uses one wrapper edge followed by 16 address bits. `HeadFrozen` enumerates all decodable positions before registration. `OpeningRoot.common` connects this full table to partial authenticated openings.
* `AuditBookProfile.checks` derives first use, registration closure and total expenditure from a local debit schedule. `PhaseDeskRates.dispatch` selects typed operations using the state before a first read. `PhaseVisit.compile` and `PhaseBuild.compile` turn concrete visits and legal replies along the actual path into a script. The switch uses five distinct keys for six tests and invokes the prefix theorem of Appendix A.

## Remaining refinement boundary

The top-level proof takes local evidence. `AuditBookJoint.Evidence` must align labels, fresh stream visits, work receipts, tree operations and registrations on one schedule. A separate replay of a permutation graph alone does not establish this. `ProtocolRun.Visited` requires actual key access, typed dispatch, decoding, and legal switch models for each relevant accepted packet. `OpeningFile.Format` supplies a typed unpacker and a decoder. The source program has a bounded tree plan and an adaptive permutation continuation. A general interleaving and the Rust implementation still require a refinement proof, including representation, cursor semantics and request coverage. Theorem 5.1 remains conditional.

## Reproduction

Use Python 3.11 or newer, Lean 4.36.0 and the prebuilt dependencies pinned in `versions.json`.

```sh
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part theorem --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part record --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
```

The `record` selection covers all new modules and their dependencies. Focused selections include `decode`, `opening`, `frozen`, `journal` and `visit`. Use `revision8` for the previous terminal selection.

The new sources were rebuilt strictly in two isolated batches of 44 and 5 modules using compiled earlier dependencies. `cold9.log` and `extra9.log` record those passes. All new results were also imported together and their axiom reports checked against individual runs. They use subsets of `propext`, `Classical.choice` and `Quot.sound`. The previous 376 modules were not all cold rebuilt. Inspect `signatures.txt` for hypotheses, `theorems.tsv` for locations, `lean-check.log` for the cumulative audit and `SHA256SUMS` for file digests. `history/README8.md` documents the earlier setup certificates.
