import TensorMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! (14) reduced to the statistics of the single-coordinate cost.
All counts are relative to the mass of the current history class.
The plane calculation uses the stated mean and mass at cost two. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TensorCost
open Filtration TensorMoment
set_option maxHeartbeats 2500000

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℚ} {R : Setoid Ω}
  {c : Ω → ℕ} {q γ : ℚ}

omit [Fintype Ω] in
theorem beyond {d j : ℕ} (h : ∀ x, c x ≤ d) (hj : d < j) (z : Finset Ω) :
    ∑ y ∈ z, μ y * coeff (c y) j = 0 := by
  apply sum_eq_zero
  intro y _
  simp [coeff,Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (h y) hj)]

theorem zero (h : ∀ x, c x = 0) (μ : Ω → ℚ) (R : Setoid Ω) (β : ℚ) :
    Local μ β R c 0 := by
  intro x j
  cases j <;> simp [h,coeff,rhs]

theorem line (cap : ∀ x, c x ≤ 1)
    (hit : ∀ x, ∑ y ∈ (fiber R x).filter (fun y => c y = 1), μ y ≤
      (∑ y ∈ fiber R x, μ y) * (γ/q)) :
    Local μ (γ/q) R c 1 := by
  intro x j
  match j with
  | 0 => simp [coeff,rhs]
  | 1 =>
    apply le_trans _ (le_trans (hit x) (le_of_eq (by simp [rhs,coeff])))
    rw [sum_filter]
    apply sum_le_sum
    intro y _
    have e : c y = 0 ∨ c y = 1 := by have := cap y; omega
    rcases e with h | h <;> simp [h,coeff]
  | k+2 =>
    have lt : 1 < k+2 := by omega
    rw [beyond cap lt]
    simp [rhs,coeff,Nat.choose_eq_zero_of_lt lt]

theorem factor (hq : 0 < q) :
    (3*q-1)/q^2 ≤ 2*(3/q) ∧ 1/q^2 ≤ (3/q)^2 := by
  constructor
  · rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos hq _) hq]
    nlinarith
  · rw [div_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg q)

theorem plane (hμ : ∀ x, 0 ≤ μ x) (hq : 0 < q) (cap : ∀ x, c x ≤ 2)
    (mean : ∀ x, ∑ y ∈ fiber R x, μ y * (c y : ℚ) ≤
      (∑ y ∈ fiber R x, μ y) * ((3*q-1)/q^2))
    (twos : ∀ x, ∑ y ∈ (fiber R x).filter (fun y => c y = 2), μ y ≤
      (∑ y ∈ fiber R x, μ y) * (1/q^2)) :
    Local μ (3/q) R c 2 := by
  intro x j
  have hp : 0 ≤ ∑ y ∈ fiber R x, μ y := sum_nonneg fun y _ => hμ y
  match j with
  | 0 => simp [coeff,rhs]
  | 1 =>
    have m := (mean x).trans (mul_le_mul_of_nonneg_left (factor hq).1 hp)
    simpa [rhs,coeff,Nat.choose_one_right] using m
  | 2 =>
    have mt := (twos x).trans (mul_le_mul_of_nonneg_left (factor hq).2 hp)
    rw [sum_filter] at mt
    apply le_trans _ (le_trans mt (le_of_eq (by simp [rhs,coeff])))
    apply sum_le_sum
    intro y _
    by_cases hy : c y = 2
    · simp [hy,coeff]
    · have lt : c y < 2 := lt_of_le_of_ne (cap y) hy
      simp [hy,coeff,Nat.choose_eq_zero_of_lt lt]
  | k+3 =>
    have lt : 2 < k+3 := by omega
    rw [beyond cap lt]
    simp [rhs,coeff,Nat.choose_eq_zero_of_lt lt]

end CST2.TensorCost
#print axioms CST2.TensorCost.beyond
#print axioms CST2.TensorCost.zero
#print axioms CST2.TensorCost.line
#print axioms CST2.TensorCost.factor
#print axioms CST2.TensorCost.plane
