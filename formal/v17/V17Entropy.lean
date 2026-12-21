import V17Walk
import V17Finish
import V17Path
import V17Trim

/-! One exception covers all witnesses and centers. The limiting
argument concerns a finite set of tapes, without a countable union
over smoothing parameters. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Walk
open V17Core V17Prior V17Trace V17Path V16Lists
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024
variable {X B Y : Type} [Fintype X] [Nonempty X] [Fintype B] [Fintype Y]
    {e : Cost} {q : ℕ} (M : Model X B Y e q)
    (hn : 0 < e.n) (hm : 0 < e.m) (hs : 0 < e.s)
    (hc : 1 ≤ e.c) (hq : 1 ≤ q) (w : Fin e.n → B)

open V17Instances

theorem monotone {W P : ℚ} {ε δ : ℝ} (h : bound e q W P ε) (le : ε ≤ δ) :
    bound e q W P δ := by
  unfold bound at *
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))) ?_))
  positivity

include hn hm hs hc hq in
theorem price (R : Finset X) (hR : M.ok R) (y : Fin e.n → Y)
    (penalty : ℚ) (hf : (penalty:ℝ) = ∑ i, M.fee (w i) R)
    (hw : 0 < V17Instances.mass M R w y) {ε : ℝ} (hg : works M w ε) :
    bound e q (V17Instances.mass M R w y) penalty ε := by
  obtain ⟨l,hd,ord,yes,lab⟩ := V17Path.ordered _ (counts M w R hR y)
  exact ordered_bound M hn hm hs hc hq w R hR y penalty hf hw hg
    (l:=l) ⟨hd,ord,yes,lab⟩

include hn hm hs hc in
theorem all_centers (large : 2^309 < q^5)
    (h : ∀ δ : ℝ, 0 < δ → ∃ ε, 0 < ε ∧ ε ≤ δ ∧ works M w ε)
    (R : Finset X) (hR : M.ok R) (y : Fin e.n → Y)
    (penalty : ℚ) (hf : (penalty:ℝ) = ∑ i, M.fee (w i) R) :
    entropy e (V17Instances.mass M R w y) penalty := by
  have pos : 1 ≤ q := by
    by_contra! neg
    rw [show q = 0 by omega] at large
    norm_num at large
  have hp : 0 ≤ penalty := by
    have z : (0:ℝ) ≤ penalty := hf.symm ▸
      (show (0:ℝ) ≤ ∑ i, M.fee (w i) R from sum_nonneg fun i _ => M.nonneg _ _ hR)
    exact_mod_cast z
  have hw : 0 ≤ V17Instances.mass M R w y :=
    sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply V17Finish.entropy _ _ _ _ hn hm hs hc hw hp large
  intro wp δ hδ
  obtain ⟨ε,_,le,hg⟩ := h δ hδ
  exact monotone (price M hn hm hs hc pos w R hR y penalty hf wp hg) le

variable [Nonempty B]

include hn hm hc in
theorem failure (ε : ℝ) (he : 0 < ε) :
    ProductAverage.prob (fun t => ¬ works M t ε) ≤ 1/2^160 := by
  refine (V17Trim.mono _ (fun t => ¬ Good (V17Prior.next M he) (test M) (start X)
    (e.c:ℝ) t) (fun _ bad ok => bad ⟨he,ok⟩)).trans ?_
  exact V17Path.simultaneous _ _ _ (by exact_mod_cast (zero_lt_one.trans_le hc)) hn hm
    (fun v _ _ b y => M.zero v b y) (fun v _ _ => M.row v)

include hn hm hs hc in
theorem uniform (large : 2^309 < q^5) : Cert M :=
  V17Trim.limit (fun ε t => works M t ε) _ _ (failure M hn hm hc)
    (fun t => all_centers M hn hm hs hc t large)

end CST2.V17Walk
