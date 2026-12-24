import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Switch, Appendix K.2

This independent arithmetic check works over the rationals. Protocol counts
are viewed as rational integers. All probability estimates, the work-count
relations, and the numerical bounds on the local fees are inputs. No claim
about a probability space, ideal oracle, or Rust implementation is made here.
-/

namespace RationalSwitch.WorkLedger

/-- Merge the tree and permutation charges for a single stopped history.
`C` is the digest space size, `d` the positive permutation correction,
and `B` the upper bound on the number of distinct starting states. -/
theorem mergeCosts {t D M P U N C d B : ℚ}
    (hD : 0 ≤ D) (hM : M = 0 ∨ 1 ≤ M) (hP : 0 ≤ P) (hU : 0 ≤ U)
    (hN : 0 ≤ N) (hNP : N ≤ P) (hbudget : M + D + P + U ≤ t)
    (hC : 0 < C) (hd : 0 < d) (hd1 : d ≤ 1) (hB : 0 ≤ B) :
    (M * (M - 1) / 2 + M * (N + U) + M * B) / C +
        P * (P + 1) / (2 * C * d) ≤
      (t - D) * ((t + 1) / (2 * C * d) + B / C) := by
  have hm : 0 ≤ M := by rcases hM with h | h <;> linarith
  have hpair : 0 ≤ M * (M - 1) := by
    rcases hM with h | h
    · rw [h]
      norm_num
    · exact mul_nonneg hm (sub_nonneg.mpr h)
  let x := t - D - M
  have hp : P ≤ x := by dsimp [x]; linarith
  have hx : 0 ≤ x := hP.trans hp
  have hr : 0 ≤ t - D := by dsimp [x] at hx; linarith
  have hnu : N + U ≤ x := by dsimp [x]; linarith
  have h1 := mul_nonneg (sub_nonneg.mpr hd1)
    (add_nonneg hpair (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) hm)
      (add_nonneg hN hU)))
  have h2 := mul_nonneg hm (sub_nonneg.mpr hnu)
  have h3 := mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ x + P + 1 by linarith)
  have h4 := mul_nonneg hD hr
  have h5 := mul_nonneg (mul_nonneg hB hd.le) hx
  dsimp [x] at h2 h3 h5
  field_simp
  linarith only [h1, h2, h3, h4, h5, hm]

/-- Given a nonnegative per-key fee, first charge at most `t-2*D` keys.
The remaining expression is a convex combination of the two endpoints
with unnormalised weights `t-2*D` and `2*D`, including for odd budgets. -/
theorem pathEndpoints {t D M P U N α β b a : ℚ}
    (hD : 0 ≤ D) (hDM : D ≤ M) (hU : 0 ≤ U) (hN : 0 ≤ N)
    (hNP : N ≤ P) (hbudget : M + D + P + U ≤ t) (hfee : 0 ≤ β + b) :
    α * D + (β + b) * N + a * (t - D) ≤
      max (β + b + a) ((α + a) / 2) * t := by
  have hn : N ≤ t - 2 * D := by linarith
  have h0 := mul_le_mul_of_nonneg_right
    (le_max_left (β + b + a) ((α + a) / 2)) (hN.trans hn)
  have h1 := mul_le_mul_of_nonneg_right
    (le_max_right (β + b + a) ((α + a) / 2)) (show 0 ≤ 2 * D by linarith)
  linarith only [h0, h1, mul_le_mul_of_nonneg_left hn hfee]

/-- All four inequalities are hypotheses on the fees at the chosen budget.
The upper bound applies throughout the range on which these hypotheses hold. -/
theorem strictEndpoints {K α β b a : ℚ} (hK : 0 < K)
    (hα : K * α ≤ 54268 / 100000) (hβ : K * β ≤ 1 / 10000)
    (hb : K * b ≤ 1 / 10 ^ 14) (ha : K * a ≤ 1 / 2 + 1 / 2 ^ 92) :
    max (β + b + a) ((α + a) / 2) < (522 / 1000) / K := by
  apply max_lt
  · apply (lt_div_iff₀ hK).mpr
    linarith only [hβ, hb, ha]
  · apply (lt_div_iff₀ hK).mpr
    linarith only [hα, ha]

/-- The complete pathwise arithmetic implication for the two-table profile.
This is an upper bound on a charge inside the expectation, not a claim
about conditional failure probabilities on individual completed traces. -/
theorem strictCharge {t D M P U N C d B α β b : ℚ}
    (ht : 0 < t) (hD : 0 ≤ D) (hDM : D ≤ M) (hM : M = 0 ∨ 1 ≤ M)
    (hP : 0 ≤ P) (hU : 0 ≤ U) (hN : 0 ≤ N) (hNP : N ≤ P)
    (hbudget : M + D + P + U ≤ t) (hC : 0 < C) (hd : 0 < d)
    (hd1 : d ≤ 1) (hB : 0 ≤ B) (hfee : 0 ≤ β + b)
    (hα : 2 ^ 128 * α ≤ 54268 / 100000)
    (hβ : 2 ^ 128 * β ≤ 1 / 10000)
    (hb : 2 ^ 128 * b ≤ 1 / 10 ^ 14)
    (ha : 2 ^ 128 * ((t + 1) / (2 * C * d) + B / C) ≤ 1 / 2 + 1 / 2 ^ 92) :
    α * D + (β + b) * N +
      ((M * (M - 1) / 2 + M * (N + U) + M * B) / C +
       P * (P + 1) / (2 * C * d)) < (522 / 1000) * t / 2 ^ 128 := by
  let a := (t + 1) / (2 * C * d) + B / C
  have he := strictEndpoints (by norm_num : (0:ℚ) < 2 ^ 128) hα hβ hb ha
  have hm := mergeCosts hD hM hP hU hN hNP hbudget hC hd hd1 hB
  rw [mul_comm (t - D)] at hm
  have hp := pathEndpoints (α := α) (a := a) (β := β) (b := b)
    hD hDM hU hN hNP hbudget hfee
  conv_rhs => rw [mul_div_right_comm]
  exact ((add_le_add_right hm _).trans hp).trans_lt (mul_lt_mul_of_pos_right he ht)

#print axioms mergeCosts
#print axioms pathEndpoints
#print axioms strictEndpoints
#print axioms strictCharge

end RationalSwitch.WorkLedger
