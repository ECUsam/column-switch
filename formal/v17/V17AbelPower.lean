import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A discrete weight identity for partial summation. Bernoulli's
inequality bounds consecutive ratios, avoiding any integral estimates. -/
open Finset
noncomputable section
namespace CST2.V17Abel
set_option maxHeartbeats 2100000

def weight (n s i : ℕ) :=
  Real.exp (Real.log ((n:ℝ)/((i:ℝ)+1)) / ((s:ℝ)+1))

theorem positive (n s i : ℕ) : 0 < weight n s i := Real.exp_pos _

theorem weight_log (n s i : ℕ) :
    ((s:ℝ)+1) * Real.log (weight n s i) = Real.log ((n:ℝ)/((i:ℝ)+1)) := by
  rw [weight, Real.log_exp, mul_div_cancel₀ _ (by positivity)]

theorem power {n : ℕ} (hn : 0 < n) (s i : ℕ) :
    (weight n s i)^(s+1) = (n:ℝ)/((i:ℝ)+1) := by
  rw [weight,← Real.exp_nat_mul, Nat.cast_succ, mul_div_cancel₀ _ (by positivity),
    Real.exp_log (by positivity)]

theorem pair {n : ℕ} (hn : 0 < n) (s i : ℕ) :
    ((s:ℝ)+1) * (i+1) * weight n s i + s * weight n s (i+1) ≤
      ((s:ℝ)+1) * ((i+1:ℕ)+1) * weight n s (i+1) := by
  have p := positive n s i
  have q := positive n s (i+1)
  have b : -2 ≤ weight n s i / weight n s (i+1) - 1 := by
    linarith only [div_pos p q]
  have e := one_add_mul_le_pow b (s+1)
  rw [add_sub_cancel,div_pow,power hn,power hn,Nat.cast_succ,Nat.cast_succ] at e
  have z : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  field_simp at e
  rw [Nat.cast_succ]
  linarith only [e]

theorem telescope {n : ℕ} (hn : 0 < n) (s i : ℕ) :
    (s:ℝ) * (∑ j ∈ range (i+1), weight n s j) ≤
      ((s:ℝ)+1) * (i+1) * weight n s i := by
  induction i with
  | zero =>
    rw [sum_range_one,Nat.cast_zero]
    linarith only [positive n s 0]
  | succ i ih =>
    rw [sum_range_succ,mul_add]
    exact (add_le_add ih le_rfl).trans (pair hn s i)

theorem total {n L : ℕ} (hn : 0 < n) (hL : L ≤ n) (s : ℕ) :
    (s:ℝ) * (∑ i ∈ range L, weight n s i) ≤ ((s:ℝ)+1) * n := by
  have le := sum_le_sum_of_subset_of_nonneg (range_mono hL)
    (f:=weight n s) (fun i _ _ => (positive n s i).le)
  refine le_trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg s)) ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have endw : weight (k+1) s k = 1 := by
    rw [weight,Nat.cast_succ,div_self (by positivity),Real.log_one,zero_div,Real.exp_zero]
  have h := telescope hn s k
  rw [endw,mul_one] at h
  rw [Nat.cast_succ]
  exact h

end CST2.V17Abel
