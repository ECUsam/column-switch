# Reading Theorem 5.2 in Lean

> **Predominantly AI-generated work.** [AI use disclosure, p. 21](../paper/Column_Switch_Hybrid_Rev3_Main.pdf#page=21)

[中文](REVIEW.zh-CN.md) · [Theorem 5.2](../paper/tex/Column_Switch_Revised.tex#L839-L853) · [Appendix D.3](../paper/Column_Switch_Hybrid_Rev3_D3.pdf) · [Appendix H.1 interface table](../paper/tex/Column_Switch_Revised.tex#L3620-L3657) · [Build instructions](README.md#reproduction)

**If two openings of one commitment pass, must the extractor return the same matrix for both?** Yes, outside the failure event. Look for the uniqueness clause in `correct` and check whether the two openings share its witness predicate.

## 1. What is the claim?

Fix the Hybrid profile, the Bear field (BabyBear or KoalaBear) and the [public seed](../paper/tex/hybrid.tex#L10-L16) before any oracle queries. The classical experiment uses one ideal compression function for authentication and work, and an independent ideal permutation for forward and inverse queries. The [work limit](../paper/tex/Column_Switch_Revised.tex#L817-L823) applies on each execution path and includes verification.

For every integer $1 \le t \le 2^{128}$ and every typed execution satisfying the premises below, Lean proves

$$
\Pr[\mathrm{Result.bad}] < \frac{843751}{10^6}\,\frac{t}{2^{128}}.
$$

The bound includes setup failure. The [denominator `WorkBudget.K`](v17/WorkBudget.lean#L15) equals $2^{128}$. The `K` in the [field configuration](v17/DualRegister.lean#L25-L36) names the extension field.

| How setup is charged | Full type printed by Lean | Probability in the conclusion |
|---|---|---|
| All setup work counts toward $t$ | [`V17Frozen.paper`](v17/audit/signatures17.txt#L1416-L1433) | [`PermBridge.mass`](v17/PermBridge.lean#L19-L26) for the permutation program |
| The extractor may replay public setup | [`V17Frozen.indexed`](v17/audit/signatures17.txt#L1434-L1449) | [`realProb`](v17/OnlineLoss.lean#L44-L54) for the actual transitions of the supplied execution |

Read [lines 22–36](v17/V17Frozen.lean#L22-L36) before the [two proofs](v17/V17Frozen.lean#L38-L59). The line `include counts f origin` adds three premises to **both** statements. The printed types above show them in place.

## 2. What counts as failure?

Compare [the paper's definition](../paper/tex/Column_Switch_Revised.tex#L799-L815) with [`Result.bad`](v17/DualDocket.lean#L70-L74). It expands to [one existential test](v17/DualDocket.lean#L50-L53) over the batch.

```lean
def Batch.bad := ∃ e ∈ b.entries, Checks e.item ∧ ¬ e.item.success
```

[Decoding](v17/V16Parse.lean#L23-L29) maps every typed submission to an entry. [`Checks`](v17/DualPacket.lean#L61-L70) tests the claims, endpoint equations, final arithmetic, work receipts, draws and authentication of all three tables. A single accepted entry suffices for failure if recovery goes wrong. The theorem uses `bad`. The adjacent `orderedBad` adds an ordering requirement.

[`Item.success`](v17/DualPacket.lean#L74-L88) applies [`ReverseChain.correct`](v17/ReverseChain.lean#L45-L47) to the extracted matrix and the claimed value.

```lean
∃ m, out = some m ∧ W m ∧ (∀ z, W z → z = m) ∧ read m = answer
```

| Clause | What to check |
|---|---|
| `out = some m` | The [extractor](v17/DualPacket.lean#L74-L81) reconstructs the keys, reverses both switches and returns a matrix. Returning `none` fails this clause. |
| `W m` | [`Root.W`](v17/DualHead.lean#L71-L72) requires agreement on at least [30,920 visible columns](v17/DualRegister.lean#L49-L59) and both anchor equalities. |
| `∀ z, W z → z = m` | Every matrix satisfying those constraints equals `m`. Even a correct evaluation cannot compensate for a second witness. |
| `read m = answer` | [`Item.read`](v17/DualPacket.lean#L83-L88) evaluates the unpacked message at this opening's point. |

**Two openings.** Within one execution, the frozen head, the anchor draws and the two committed scalars fix `W`. The evaluation point can change while `W` stays fixed. Applying uniqueness to the two recovered matrices gives the same matrix and both claimed evaluations. Lean states exactly this in [`repeated`](v17/DualPacket.lean#L106-L109).

## 3. What must the execution supply?

The table groups the obligations by meaning. Some live inside the types of the inputs. The printed signatures above give the complete quantifiers.

| Shared input | Requirement |
|---|---|
| [Tape and setup](v17/V17Frozen.lean#L22-L31) | `E` identifies the finite tape with the product of answer coordinates. [`Blocks`](v17/V16RankComplete.lean#L17-L21) requires each complete tail array to be uniform. The two arrays may be correlated. |
| [Keys](v17/GatePath.lean#L18-L32) and [first reads](v17/V17Register.lean#L47-L69) | The codec identifies gate, work and post-receipt keys. The table uses allowed rates and splits each answer into a typed value and an auxiliary index. Lookup sees the pre-read state and the other coordinates. |
| [`Logs` and `counts`](v17/V16ParseView.lean#L20-L40) | Raw queries agree with parsed rows and layout. Work, key and registration counts obey their bounds. Distinct compression inputs plus permutation entries and external registrations total at most $t$ on every path. |
| [`f`](v17/HybridTargetsTape.lean#L91-L101) | The tape supplies answers in order. Equal pasts determine whether the next read occurs, its input and frame, and the registrations already known. |
| [`origin`](v17/V17Register.lean#L195-L204) | On ready logs outside [setup exclusions](v17/V16Concrete.lean#L54-L59) and code failure, every checked entry must have the [specified first-read receipts](v17/V17Register.lean#L164-L176). Lean derives `connections` from this `Source` premise. |

**Fully charged setup.** [`cells`](v17/PermCells.lean#L49-L77) partitions the tape according to the simulator's branch probabilities, including inverse queries. At each terminal cell the output, permutation count and graph must agree with the log.

**Indexed setup.** At each [fresh step](v17/OnlineLoss.lean#L20-L33), the actual expectation of any rational test in $[0,1]$ may exceed its model expectation by at most the increment in the permutation allowance. [`Matches`](v17/OnlineLoss.lean#L53-L54) equates the joint distribution of the model output and fresh count with the tape average. [`alloc`](v17/V17Frozen.lean#L51-L56) bounds that count on each tape by the public count plus [122,881](v17/HybridBudget.lean#L12). The execution tree allows $t+122881$ fresh steps. The final bound still uses $t$.

**Where the paper takes over.** Appendix D.3 constructs the [logs and tape](../paper/tex/hybrid.tex#L304-L367), establishes [`Source`](../paper/tex/hybrid.tex#L369-L441), relates [accepted submissions to `Result.bad`](../paper/tex/hybrid.tex#L443-L462) and proves the [joint execution law](../paper/tex/hybrid.tex#L464-L536) by hand. The [tail list bound](v17/V17Cost.lean#L49-L53) is proved in Lean and [used in both proofs](v17/V17Final.lean#L37-L56). Rust parsing, compiled code and concrete hash implementations remain outside this guarantee.

## Checking the evidence

The archived [`#check` commands](v17/audit/CheckV17.lean#L318-L319) report theorem types. The [`#print axioms` commands](v17/audit/CheckV17.lean#L547-L548) report logical dependencies. [Both reports](v17/v17-axioms.log#L227-L228) list `propext`, `Classical.choice` and `Quot.sound`. Execution premises are theorem arguments, so they appear in the types.

From the repository root, run `python -B formal/v17/evidence17.py` to check the saved evidence. [Rebuild with Lean](README.md#reproduction) to check the proofs afresh.
