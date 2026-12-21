import V17Prior
import V17Order
import V17Trace
import V17Abel
import V17Sum

/-! The labels of a witness order its positive hit counts. Only those
coordinates are visited. Summation by parts uses simultaneous bounds on
all prefixes and charges the initial log mass just once. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Walk
open V17Core V17Prior V17Trace V17Path V16Lists
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {X B Y : Type} [Fintype X] [Nonempty X] [Fintype B] [Fintype Y]
    {e : Cost} {q : ℕ} (M : Model X B Y e q)
    (hn : 0 < e.n) (hm : 0 < e.m) (hs : 0 < e.s)
    (hc : 1 ≤ e.c) (hq : 1 ≤ q) (w : Fin e.n → B)

def count (R : Finset X) (y : Fin e.n → Y) (i : Fin e.n) :=
  (R.filter (M.hit (w i) (y i))).card

omit [Nonempty X] in
theorem counts (R : Finset X) (hR : M.ok R) (y : Fin e.n → Y) (i : Fin e.n) :
    count M w R y i ≤ e.m :=
  (card_filter_le ..).trans_eq (M.card R hR)

omit [Nonempty X] in
theorem total (R : Finset X) (y : Fin e.n → Y) {l : List (Step e.n e.m)}
    (order : V17Order.Order (count M w R y) l) :
    (V17Instances.mass M R w y : ℝ) =
      ∑ i ∈ range l.length, V17Order.frac hn (count M w R y) l i := by
  rw [V17Order.all hn order]
  simp only [V17Instances.mass,count,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]

def works (ε : ℝ) := ∃ he : 0 < ε,
    Good (V17Prior.next M he) (test M) (start X) (e.c:ℝ) w

def bound (e : Cost) (q : ℕ) (W penalty : ℚ) (ε : ℝ) : Prop :=
      (e.s * ((W:ℝ) - e.n * (e.b/(e.m:ℝ))) - ((e.s:ℝ)+1) * penalty) * Real.log q ≤
          (W:ℝ)*Real.log ((e.c:ℝ)*e.m) + Real.log ((e.n:ℝ)*2^160) +
            ((e.s:ℝ)+1)*(W:ℝ)*Real.log (((e.s:ℝ)+1)*e.n/((e.s:ℝ)*(W:ℝ))) +
            ((e.s:ℝ)+1)*((W:ℝ) + (e.x:ℝ)*Real.log q + (e.n:ℝ)*ε)

include hn hm hs hc hq in
theorem ordered_bound (R : Finset X) (hR : M.ok R) (y : Fin e.n → Y)
    (penalty : ℚ) (hf : (penalty:ℝ) = ∑ i, M.fee (w i) R)
    (hw : 0 < V17Instances.mass M R w y) {ε : ℝ} (hg : works M w ε)
    {l : List (Step e.n e.m)} (o : V17Order.Order (count M w R y) l) :
    bound e q (V17Instances.mass M R w y) penalty ε := by
  obtain ⟨he,good⟩ := hg
  let p := V17Order.frac hn (count M w R y) l
  let st := pre (V17Prior.next M he) w y (start X) l
  let z := logAt (V17Prior.next M he) (test M) w y (start X) l
  let f := fun i => M.fee (w (V17Order.idx hn l i)) R
  let g := fun i => value R (st i)
  have pos : 0 < (e.c:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hc)
  have cell (i : ℕ) (hi : i < l.length) :=
    V17Prior.step M he (st i) l[i].1 l[i].2 (w l[i].1) (y l[i].1) R hR
      (o.count _ (List.getElem_mem hi)).symm
  have price : ∀ i, i < l.length →
      (e.s * (p i - e.b/(e.m:ℝ)) - ((e.s:ℝ)+1)*f i) * Real.log q ≤
        p i * (z i - ((e.s:ℝ)+1)*Real.log (p i)) +
        ((e.s:ℝ)+1)*(p i + (g (i+1) - g i) + ε) := by
    intro i hi
    unfold p z g st f
    rw [V17Order.label hn o i hi,V17Order.get hn i hi,logAt_eq _ _ _ _ _ _ i hi,
      pre_succ _ _ _ _ _ i hi]
    exact (cell i hi).2
  have prefixes := prefix_bound (V17Prior.next M he) (test M) w y (start X) l good
    o.dup o.sort pos hn hm (fun i hi => (cell i hi).1)
  have W := total M hn w R y o
  have pw : 0 < ∑ i ∈ range l.length, p i := W ▸ (show 0 < (V17Instances.mass M R w y : ℝ)
    by exact_mod_cast hw)
  have bp : 0 ≤ Real.log ((e.n:ℝ)*2^160) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hn)
      (one_le_pow₀ (by norm_num)))
  have ab := V17Abel.weighted hn hs (V17Order.len o) bp (V17Order.mass hn o hm)
    (V17Order.decreasing hn o) pw prefixes
  have fees : (∑ i ∈ range l.length, f i) ≤ (penalty:ℝ) := by
    rw [hf]
    exact V17Order.fee hn o (fun i => M.fee (w i) R) (fun i => M.nonneg _ R hR)
  have init : -(e.x:ℝ) * Real.log q ≤ g 0 := by
    unfold g st
    rw [pre_zero]
    exact V17Prior.initial M R hq
  refine V17Sum.accumulate (g:=g) (c:=(e.c:ℝ)) (b:=e.b) (e:=z) hs hm hq he
    (V17Order.len o) W fees (nonpos R (st l.length)) init price ?_
  rw [W]
  exact ab

end CST2.V17Walk
