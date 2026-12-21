import V17KL

/-! Hit and miss parts of the same mixture. The unused prior mass
may be positive, and zero atoms incur zero divergence. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17KL
set_option maxHeartbeats 800000

theorem tangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u - v ≤ u * log (u/v) := by
  rcases hu.eq_or_lt with h|h
  · rw [← h,zero_mul]
    linarith
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hv h)) h.le
  rw [mul_sub,mul_div_cancel₀ _ h.ne',log_div hv.ne' h.ne'] at he
  rw [log_div h.ne' hv.ne']
  linarith

theorem atom {u v p : ℝ} (H : Prop) [Decidable H]
    (hu : 0 ≤ u) (hv : 0 < v) (hp : 0 < p) :
    let z := if H then u else 0
    p * (z/p * log (z/p/v)) + z * log p + (u-z) - v ≤ u * log (u/v) := by
  dsimp only
  by_cases hh : H
  · rw [ite_eq_left hh]
    rcases hu.eq_or_lt with h|h
    · simp only [← h,zero_div,zero_mul,mul_zero]
      linarith
    rw [← mul_assoc,mul_div_cancel₀ _ hp.ne', log_div (div_pos h hp).ne' hv.ne',
      log_div h.ne' hp.ne',log_div h.ne' hv.ne']
    linarith
  · simpa only [ite_eq_right hh,zero_div,zero_mul,mul_zero,zero_add,sub_zero] using tangent hu hv

variable {X : Type} [Fintype X]

theorem split (u prior : X → ℝ) (H : X → Prop) [DecidablePred H] (p : ℝ)
    (hu : ∀ x, 0 ≤ u x) (hs : ∑ x, u x = 1)
    (hv : ∀ x, 0 < prior x) (ht : ∑ x, prior x ≤ 1)
    (hp : 0 < p) (hit : ∑ x, (if H x then u x else 0) = p) :
    p * KL (fun x => (if H x then u x else 0)/p) prior + p * log p - p ≤ KL u prior := by
  have h := sum_le_sum (s:=univ) fun x _ => atom (H x) (hu x) (hv x) hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hs,hit] at h
  unfold KL
  linarith

end CST2.V17KL
