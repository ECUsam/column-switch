# Column Switch in Lean 4

Anonymous CST2 supplement · Revision 16 · 20 December 2026

The two-anchor Hybrid development now constructs the adaptive ledger, parses the frozen journal, and charges the physical row sampler. Start with `V16Final.lean`. All names below are relative to `CST2`.

## What to check

| Declaration | Meaning |
| --- | --- |
| `V16Final.residual` | Conditional on the typed execution and stream bindings, the real bad-output mass is strictly below `0.843751 t / 2^128 + V16ListWords.cost F p`. No numerical assumption on that last quantity is needed. |
| `V16Final.paper` | The paper's target follows if the sum of the six remaining event probabilities is at most `13 / 2^160`. This is a sufficient certificate, still an argument to this theorem. |
| `V16Final.indexed` | A matched-execution variant allows 122,881 further calls in the online setup accounting. It requires the same score certificate, a matching law and allocation. |

Here `1 ≤ t ≤ 2^128`. Each permutation theorem uses the ideal bidirectional permutation program and its cell partition. The output event remains `DualDocket.Result.bad`. A checked opening fails to produce a unique packed witness with the required raw evaluation. The extra docket used for charging never replaces that output. `V16Hybrid.retained` checks the length even when some setup row times out.

## Proof structure

1. **P0.** `V16Index.Index.test` takes a key and all answers except its own. `V16Index.At` matches the entire one-key test after splitting a uniform answer into the observed sample and a suffix. The test selected for the ledger is disabled if the description exceeds its tariff. `V16Index.reads` uses the local fee theorem to prove that a matching protocol read passes this guard. `V16Sharing.criterion` characterizes when multiple reported tests admit one common index. `V16Menu.one` and `V16Schedule.audit` derive the history bounds, including a guessed receipt and repeated accesses. The two head tests, ten switch tests and nine terminal tests cover 23 raw events. A switch can charge a potential crossing before its last fold.
2. **P1.** The parser derives the masks, eight-channel columns, high-bit splits, shifts, arithmetic packets and sampled positions from a typed wire, shared streams and one chronological journal. `V16Parse.alignedView` and `alignedRun` prove the previous alignment interface. `V16Binding.clear` uses the same loaded records with the new ledger. Empty and repeated submissions are allowed.
3. **P2.** For a mother word of dimension `k` evaluated at `n` distinct points, each row independently samples `d` taps with replacement over the quadratic field of size `q`. A union over nonzero messages and sets of `Z+1` positions costs at most `q^k choose(n,Z+1) (1/q + ((k−1)/n)^d)^(Z+1)`. `V16Zero.sharp` checks a bound of `2^−256` for each tail, for both Bear primes. The 126-word reader interleaves one index and two accepted 31-bit limbs per tap. Each rejection consumes a word. `V16TailWords.transfer` bounds completed outcomes without conditioning on completion. `V16Hybrid.raw` bounds timeout or distance failure by less than `2^−169 + 2^−255`.
4. **Lists.** `V16Lists` checks rational gaps and deterministic list reductions at thresholds 4608 and 640. `V16ListWords.recover`, `V16RankOctet` and `V16Concrete.from_words` connect the two simultaneous lists to the exact masked octets. `V16SwitchBuild` constructs all three fold tables from each verifier block. The remaining cost is the sum over both tails of the failure probabilities of `projected`, `lines` and `remainder`. These are explicit finite predicates in `V16Lists.lean`. The rational gap checks alone do not establish these probabilities.

## Model boundary

Inspect `V16Concrete.connections` and `linked`, `V16Index.At`, `V16Parse.Logs`, `Counts`, `HybridTargetsTape.Online` and `PermCells.Nodes`. The execution must bind the observed tests to the actual fresh keys, with valid receipts and the same test function on every answer. Type-correct packets alone need not satisfy this requirement. The caller also supplies the machine and its codec, the tape equivalence, truthful log layout and counts, and a realization of the permutation simulation. `V16RankComplete.Blocks` requires uniformity of each entire row array. `fromProduct` derives it from an explicit product decomposition. No independence between the two arrays is needed. The byte decoder, Rust binary and concrete cryptographic primitives remain outside this development.

## Reproduce

Use Python 3.11 or later. The first two commands inspect the recorded evidence and dependency graph. The last two are alternative fresh builds. Use Lean 4.36.0 and Git on PATH and replace `PKGS` with the directory of the prebuilt packages pinned in `versions.json`.

```sh
python -B evidence16.py
python -B verify.py --plan --part v16
python -B verify.py --packages PKGS --part v16 --jobs 3 --threads 1
python -B verify.py --packages PKGS --part all --jobs 3 --threads 1
```

The parts `v16-p0`, `v16-p1` and `v16-p2` isolate the corresponding proof families. `v16` includes all new modules and their dependency closure. `all` includes the full project. The archive also includes 146 upstream ArkLib sources and attribution in `ARKLIB_NOTICE.md`.

## Evidence

Revision 16 adds 56 modules and 198 named theorems or lemmas. The 663 project modules contain 3057 indexed results. The 607 previous project sources were compared byte for byte with V15. The incremental audit re-elaborated every new module in a separate directory with warnings as errors and reused compiled dependencies. The joint import checks the signatures and axiom reports of all new declarations. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.

See `strict16.log`, `audit/CheckV16.lean`, `v16-axioms.log`, `signatures.txt`, `theorems.tsv`, and `SHA256SUMS`. The V15 guide is retained in `history/README15.md`. The full cold build was not repeated for this revision.
