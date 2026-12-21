# Column Switch in Lean 4

Anonymous CST2 supplement · Revision 15 · 20 December 2026

This revision discharges the deterministic extraction obligation for the typed, two-anchor Hybrid verifier. The event `DualDocket.Result.bad` means that some checked opening fails to yield a unique packed witness with the claimed raw evaluation. The prefix `CST2.` is omitted below.

## Check the result

Python 3.11 or later suffices for the first two commands. Actual elaboration uses Lean 4.36.0 and Git on PATH. Replace `PKGS` with the parent directory of the prebuilt packages pinned in `versions.json`. All commands run at the extracted archive root.

```sh
python -B evidence15.py
python -B verify.py --plan --part soundoff
python -B verify.py --packages PKGS --part recovery --jobs 3 --threads 1
python -B verify.py --packages PKGS --part soundoff --jobs 3 --threads 1
python -B verify.py --packages PKGS --part all --jobs 3 --threads 1
```

Choose one of the last three commands. The recovery selection contains 178 project modules. The soundoff selection includes the full V15 additions and their dependencies, 223 project modules in total. The all selection includes all 607 project modules. These scopes also rebuild 146 bundled upstream ArkLib sources. A complete Hybrid selection is available with `--part hybrid`. Use `--part revision14` for the previous selection.

## Proof route

1. `DualRegister.parent` constructs the physical punctured head on the frozen rows at first registration. Its row set, double anchor, characteristic and two committed scalars are shared across openings. `DualHeadArk.limit` invokes the shifted-height result at agreement 30,920. `DualPackBear.root` uses the quadratic symbol and the characteristic-power Frobenius map.
2. `DualPacket.Checks` describes four row declarations, two scalar equations, the trace-dual read, two sets of transmitted polynomial coefficients, ordinary terminal checks, three receipts and authenticated rows. `DualJournal.observed` and `sampled` recover frozen rows in draw order. `DualWork.restoreInput` identifies the work preimage by scanning raw compression queries, and `DualJournal.work_keys` reconstructs the post-receipt keys.
3. `DualEndPort.build` derives the terminal weight and residual from the last switch. `DualEnd.recover` uses the seven-difference reconstruction and the eight ordinary checks. `DualTurn.Switches.recover` reverses two concrete three-fold switches. Each block has 34 seeds and uses 27 coordinates in its old batch. The endpoint checks use the authenticated values and preserve repeated addresses.
4. `DualRecover.recover` performs the reverse run and invokes the head interpolator on its actual support. `DualPackRaw.extracted` proves the value on a matrix over `ZMod p`. `DualCommon.unique_message` proves that all accepted openings at a single commitment have the same unique witness whenever the result is clean.
5. `DualPacket.count` gives 23 local tests per checked opening. These comprise two head tests, twelve switch tests and nine terminal tests. `DualCharges.Audit.gates` constructs the failure function from all filings at each slot. No global extraction predicate is given to that constructor. `DualHeadTape.registered` provides the two local head charges for the stated two-history experiment. `DualEndRates.certified` gives the terminal estimates.
6. `DualSound.soundOff` proves the V14 implication for the ordered event. `DualSound.before_stop` proves equivalence with the ordinary event when parsing is ready. `DualBound.soundOff` gives the ordinary form with the parser stop in the excluded events. `DualBound.certified`, `indexed` and `full` use the ready branch so the stop is charged just once. Their signatures contain no caller-supplied `Hybrid.SoundOff` or arbitrary terminal bad predicate.

## Scope of the claim

For the finite model, the conclusion is strictly less than 0.843751 t / 2¹²⁸ when 1 ≤ t ≤ 2¹²⁸. The model fixes 108, 41 and 32 draws. The theorem is conditional on concrete input laws and consistency constraints.

- `DualPacket.Loaded` checks the first zero coordinate and the two equalities between frozen tail lookups and the mask and column arrays. `DualSound.Aligned` also requires the observed journal to match the execution. The typed switch data contain the pointwise wiring identities for the linear forms and folds.
- `DualCharges.Audit` requires a causal path, valid stage tariffs, fresh labels and low words, plus per-slot conditional bounds or the guessing alternative. The posted failure predicate is computed from local tests and extra syntactic filings. Deriving these laws for a general adversarial scheduler remains open.
- `DualDocket.Batch.code` is an explicit failure of the tail distance tests. The theorem requires its probability to be at most 14 / 2¹⁶⁰. Indexed setup also requires the row sampling laws. The permutation transfer uses either matching execution laws or the concrete per-node partitions of the online interface.
- The parser, codecs, streams and ideal primitives are mathematical interfaces. The results do not certify a Rust executable, prove a concrete hash behaves randomly, or give an executable complexity theorem for classical finite interpolation.

## Audit record

The project contains 607 CST2 modules and 2,859 named results. The 575 prior sources were retained byte for byte. All 32 additions were compiled with warnings as errors, rechecked against the pinned V14 and ArkLib dependencies, and imported together. The new 153 reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. Earlier evidence is retained for unchanged dependencies. The full 607-module cold build is available through the verifier.

`strict15.log` records the new elaborations. `audit/CheckV15.lean` contains the joint inspection commands. `v15-axioms.log` records its axiom output. `signatures.txt` includes the key structures and theorem types, `theorems.tsv` lists source lines and `SHA256SUMS` covers the package. Run `evidence15.py` for consistency checks only. The previous guide is in `history/README14.md` and upstream attribution is in `ARKLIB_NOTICE.md`.
