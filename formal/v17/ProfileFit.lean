import SingleReply
import Thresholds

/-! Appendix A.3. The numerical bound is nonnegative on admissible
distance and agreement parameters. The printed threshold schedules
apply with four free coordinates on the first fold and three later. -/
namespace CST2.SingleReply

theorem p_nonneg (strong first : Bool) (Q n Z T L m R : ℕ) (S : ℕ → ℕ)
    (hZT : Z < T) (hT : T ≤ n) : 0 ≤ p strong first Q n Z T L m R S := by
  have hc : 0 ≤ Retain.rate n Z T := zero_le_one.trans (Retain.rate_one_le hZT hT)
  unfold p
  refine Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg ?_ (Eliminate.cost_nonneg ..)) (Nat.cast_nonneg _)
  unfold Witness.count
  split
  · refine Finset.sum_nonneg fun d _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) ?_
    exact pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hc _)) _
  · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _

theorem scheduled (packed : Bool) (k i R : ℕ) (hi : i ∈ ({1,2,3} : Finset ℕ))
    (hR : R = 27 ∨ R = 34) :
    Witness.Schedule (Witness.threshold packed k i R) (R + free (decide (i = 1))) := by
  simpa [free] using Witness.schedule packed k i R hi hR

end CST2.SingleReply

#print axioms CST2.SingleReply.p_nonneg
#print axioms CST2.SingleReply.scheduled
