# Column Switch in Lean 4

Anonymous CST2 research supplement, revision 10, 20 December 2026. This release adds 50 modules and 192 named theorems and lemmas. The archive has 475 modules and 2198 named results. All 425 previous Lean sources are byte-identical.

## Scope

Start with `CST2.FlowCertified.paper` and `CST2.FlowCertified.agreement`. Both use one fixed setup key, a Swift or Dense16 profile over a quadratic Bear field, an explicit field numbering, a bounded tree plan, gate labels, a stage map, typed control instructions and a packet format. For \(1\le t\le 2^{128}\), with \(a+b\le t\), the bound on the original failed-opening event is

\[
\Pr[\mathcal F] < 0.875020\,t/2^{128}.
\]

The agreement statement keeps the original premises on freezing, the complete-table anchor and matching identifiers. Neither theorem changes the acceptance predicate. The conclusion is conditional on the local insertion property `FlowCertified.Writes`. The complete implementation of Theorem 5.1 still needs a concrete protocol instance.

## What to inspect

| Entry point under CST2 | Role |
|---|---|
| `FlowActual.actual`, `FlowActual.returned` | Replay the selected joint branch and identify the returned file with the state machine output. |
| `FlowLedger.book`, `FlowCharges.budget` | Build the accounting record, including independently reserved tree reads and registration rows. Observing a tree coordinate incurs no additional stream or work charge. |
| `FlowDraw.selected`, `FlowUse.sound`, `FlowDelivery.first` | A draw determines both the instruction and test. A slip requires successful decoding of the actual requested prefix. Locate the paid first transition and its continuation value. |
| `FlowSupplyExact.exact_reach` | Show that the local first-answer and replay rules describe exactly the histories realized by tapes. |
| `FlowEmit.need`, `FlowInsert.checked` | Compile typed packet builders into receipts for all relevant decoded output slots. |
| `FlowBatch.exact_edits`, `FlowBatch.compile` | Check a finite list of edits. With an empty initial file, only transitions introducing a new item require a certificate. |
| `FlowPaper.paper` | Alternative entry point for a supplied parser with a local invariant. |

The controller reserves \(a\) tree reads and \(b\) registration rows. It pays one unit for every work call and the padded key length plus the squeeze count for every frame, including replays. The graph size plus the number of work calls is at most \(t-a-b\). The tree plan is truncated at its caps, retaining the final allowed batch and relabelling registrations. Later frames may depend on tree observations. The tree plan itself depends on initialization and prior tree answers.

## Remaining obligations

An implementation must instantiate the source and certify the initial output and genuinely new item values at every reachable transition before the horizon. The optional typed builder must agree, after erasure, with the actual unpacker for every setup value. This includes rejection. A single-seed builder must also prove rejection at other seeds. Copying, dropping and reordering need no new receipt. Reinsertion after deletion is checked again. These proofs still require valid stage primitives and the actual algebraic path.

The front end does not yet cover arbitrary interleaving in both directions, including tree actions chosen from intermediate permutation replies, or unrestricted raw inverse calls. The concrete byte parser, field representation, limb cursors, archive address order and Rust equivalence remain outside this result.

## Reproduction

Use Python 3.11 or newer, Lean 4.36.0 and the prebuilt dependencies pinned in `versions.json`. Replace `PATH_TO_LAKE_PACKAGES` with the dependency directory.

```sh
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part theorem --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --part controller --compare
python -B verify.py --packages PATH_TO_LAKE_PACKAGES --compare
```

The `controller` selection covers all revision 10 modules and dependencies. Focused groups are `runtime`, `receipts` and `treelimit`. Use `revision9` for the prior terminal selection. On a memory-limited host use `--jobs 2 --threads 1`.

The new sources were strictly rebuilt in two isolated batches against the compiled revision 9 dependencies and Mathlib. The second batch reused checked modules from the first. The 425 earlier sources were not all cold rebuilt. See `cold10.log`, `extra10.log`, the combined audit in `lean-check.log`, and the declarations in `signatures.txt`. The standard dependency set is limited to `propext`, `Classical.choice` and `Quot.sound`. The file `theorems.tsv` indexes each named result and its source line. `SHA256SUMS` covers the archive contents. The previous descriptions are in `history/README9.md` and `history/Revision9.md`.
