import V17AbelPower
import Mathlib.Data.Nat.Choose.Basic

/-! Two elementary logarithmic bounds. The first controls the cost
of choosing a prefix. The second is the weighted log-sum inequality. -/
open Finset
noncomputable section
namespace CST2.V17Abel
set_option maxHeartbeats 2000000

theorem choose {n v : ℕ} (hv : v ≤ n) (s : ℕ) :
    Real.log (n.choose v : ℝ) ≤ ∑ i ∈ range v, ((s:ℝ)+1) * Real.log (weight n s i) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h : 0 < (n.choose (v+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hv)
    have g : 0 < (n.choose v:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hstep : (n.choose (v+1):ℝ) ≤ n.choose v * ((n:ℝ)/(v+1)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have eq := (Nat.choose_succ_right_eq n v).trans_le
        (Nat.mul_le_mul_left (n.choose v) (Nat.sub_le n v))
      exact_mod_cast eq
    rw [sum_range_succ,weight_log]
    have hn : 0 < n := by omega
    have step := Real.log_le_log h hstep
    rw [Real.log_mul g.ne' (by positivity)] at step
    exact step.trans (add_le_add_left (ih (by omega)) _)

theorem scalar {p w z : ℝ} (hp : 0 < p) (hw : 0 < w) (hz : 0 < z) :
    p * (Real.log w - Real.log p) ≤ p * Real.log z + (w / z - p) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < w / z / p by positivity)) hp.le
  rw [Real.log_div (by positivity) hp.ne',Real.log_div hw.ne' hz.ne',
    mul_sub p (w / z / p) 1, mul_div_cancel₀ _ hp.ne', mul_one] at h
  linarith only [h]

theorem logarithm {n s L : ℕ} {p : ℕ → ℝ}
    (hn : 0 < n) (hs : 0 < s) (hL : L ≤ n)
    (hp : ∀ i, i < L → 0 < p i ∧ p i ≤ 1)
    (hw : 0 < ∑ i ∈ range L, p i) :
    ∑ i ∈ range L, p i * (Real.log (weight n s i) - Real.log (p i)) ≤
      (∑ i ∈ range L, p i) *
      Real.log (((s:ℝ)+1)*n / (s * (∑ i ∈ range L, p i))) := by
  let W := ∑ i ∈ range L, p i
  let z := ((s:ℝ)+1)*n / (s * W)
  have hW : 0 < W := hw
  have hz : 0 < z := by unfold z; positivity
  have weight_sum : (∑ i ∈ range L, weight n s i) / z ≤ W := by
    rw [div_le_iff₀ hz]
    unfold z
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (total hn hL s) hW.le]
  have h := sum_le_sum (s:=range L) fun i hi =>
    scalar (hp i (mem_range.mp hi)).1 (positive n s i) hz
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib] at h
  have heq : ∑ x ∈ range L, weight n s x / z = (∑ x ∈ range L, weight n s x) / z := by
    simp only [div_eq_mul_inv, ← sum_mul]
  rw [heq] at h
  exact h.trans (add_le_of_nonpos_right (sub_nonpos.mpr weight_sum))

end CST2.V17Abel
