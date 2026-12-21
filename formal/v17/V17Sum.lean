import V17Abel

/-! Sum over the positive-mass rows. The potential telescopes on
that prefix. Only nonnegative error allowances are extended to n. -/
open Finset
noncomputable section
namespace CST2.V17Sum
set_option maxHeartbeats 3000000

theorem accumulate {L n m b s x q : ℕ} {p f g e : ℕ → ℝ} {c penalty ε W : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hq : 1 ≤ q) (hε : 0 < ε) (hL : L ≤ n)
    (hW : W = ∑ i ∈ range L, p i)
    (hf : (∑ i ∈ range L, f i) ≤ penalty)
    (hend : g L ≤ 0) (hstart : -(x:ℝ)*Real.log q ≤ g 0)
    (h : ∀ i, i < L →
      (s * (p i - b/(m:ℝ)) - ((s:ℝ)+1)*f i) * Real.log q ≤
        p i * (e i - ((s:ℝ)+1)*Real.log (p i)) +
          ((s:ℝ)+1)*(p i + (g (i+1) - g i) + ε))
    (hAbel : (∑ i ∈ range L, p i * (e i - ((s:ℝ)+1)*Real.log (p i))) ≤
        W * Real.log (c*m) + Real.log ((n:ℝ)*2^160) +
        ((s:ℝ)+1)*W*Real.log (((s:ℝ)+1)*n/((s:ℝ)*W))) :
    (s * (W - n * (b/(m:ℝ))) - ((s:ℝ)+1) * penalty) * Real.log q ≤
        W*Real.log (c*m) + Real.log ((n:ℝ)*2^160) +
          ((s:ℝ)+1)*W*Real.log (((s:ℝ)+1)*n/((s:ℝ)*W)) +
          ((s:ℝ)+1)*(W + (x:ℝ)*Real.log q + (n:ℝ)*ε) := by
  have sumh := sum_le_sum (s:=range L) (fun i hi => h i (mem_range.mp hi))
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib,
    sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul, ← hW] at sumh
  have hln : (L:ℝ) ≤ n := by exact_mod_cast hL
  have hq' : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hcost : (L:ℝ)*(b/(m:ℝ)) ≤ n*(b/(m:ℝ)) :=
    mul_le_mul_of_nonneg_right hln (by positivity)
  have hlog := mul_le_mul_of_nonneg_right hln hε.le
  have hdrop : g L - g 0 ≤ (x:ℝ) * Real.log q := by linarith only [hend,hstart]
  refine le_trans ?_ (sumh.trans (add_le_add hAbel ?_))
  · apply mul_le_mul_of_nonneg_right _ hq'
    exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left hcost W) (Nat.cast_pos.mpr hs).le)
      (mul_le_mul_of_nonneg_left hf (by positivity))
  · exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hdrop) hlog) (by positivity)

end CST2.V17Sum
