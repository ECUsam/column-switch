import WorkLedger

namespace RationalSwitch.Numeric

def correction (t : ℚ) : ℚ := 1 - (t - 1) / (2^1344 * 2^256)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- Uniform in the entire query range. The simulator uses only the two numerical
caps on the initial tree states and on post-gate conditional costs. -/
theorem budget {t B ξ : ℚ} (ht : 1 ≤ t) (ht' : t ≤ 2^128)
    (hB : B ≤ 327679) (hx : ξ ≤ 1 / 2^115) :
    0 < correction t ∧ correction t ≤ 1 ∧
    (2:ℚ)^128 * (ξ * (1 + 2^64 * t) / 2^256) ≤ 1 / 10^14 ∧
    (2:ℚ)^128 * ((t + 1) / (2 * 2^256 * correction t) + B / 2^256) ≤
       1 / 2 + 1 / 2^92 := by
  have hm : 1 - 1 / (2:ℚ)^128 ≤ correction t := by
    unfold correction
    apply sub_le_sub_left
    apply (div_le_iff₀ (by norm_num : (0:ℚ) < 2^1344 * 2^256)).mpr
    exact (sub_le_self t (by norm_num : (0:ℚ) ≤ 1)).trans (ht'.trans (by decide +kernel))
  have hpos : 0 < correction t := lt_of_lt_of_le (by norm_num) hm
  refine ⟨hpos, sub_le_self 1 (div_nonneg (sub_nonneg.mpr ht) (by norm_num)), ?_, ?_⟩
  · have ht0 : 0 ≤ t := le_trans (by norm_num : (0:ℚ) ≤ 1) ht
    have hc : ξ * (1 + 2^64 * t) ≤ (1 / 2^115) * (1 + 2^64 * (2:ℚ)^128) :=
      mul_le_mul hx (add_le_add_right (mul_le_mul_of_nonneg_left ht' (by norm_num)) _)
        (add_nonneg (by norm_num) (mul_nonneg (by norm_num) ht0)) (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hc (by norm_num : (0:ℚ) ≤ 2^256))
      (by norm_num : (0:ℚ) ≤ 2^128)) (by norm_num)
  · have hdiv : (t + 1) / (2 * 2^256 * correction t) ≤
        ((2:ℚ)^128 + 1) / (2 * 2^256 * (1 - 1/2^128)) := by
      apply div_le_div₀ (by norm_num) (add_le_add_left ht' _)
      · norm_num
      · exact mul_le_mul_of_nonneg_left hm (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add hdiv (div_le_div_of_nonneg_right hB (by norm_num : (0:ℚ) ≤ 2^256)))
      (by norm_num : (0:ℚ) ≤ 2^128)) (by norm_num)

end RationalSwitch.Numeric
