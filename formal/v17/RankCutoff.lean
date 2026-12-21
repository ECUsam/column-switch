import SingleReply

/-! The strengthened A.1 sieve is uniformly safe to substitute in A.3.
No claim of strict improvement is needed for individual folds. -/
open Finset
namespace CST2.RankCutoff
open Retain Witness SingleReply

variable {n Z T : ℕ}

theorem subset (hZT : Z < T) (hT : T ≤ n) (S : ℕ → ℕ) (j : ℕ) :
    ranks true n (rate n Z T) S j ⊆ ranks false n (rate n Z T) S j := by
  intro d hd
  obtain ⟨hi,hd⟩ := mem_filter.mp hd
  have hd' : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hi).1
  exact mem_filter.mpr ⟨hi,hd.trans (weaken hZT hT hd')⟩

theorem count_le (hZT : Z < T) (hT : T ≤ n) (Q L : ℕ) (S : ℕ → ℕ) (J j : ℕ) :
    Witness.count true Q n L (rate n Z T) S J j ≤
      Witness.count false Q n L (rate n Z T) S J j := by
  unfold Witness.count
  split
  · apply sum_le_sum_of_subset_of_nonneg (subset hZT hT S j)
    intro d _ _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
      (pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (zero_le_one.trans (rate_one_le hZT hT)) _)) _)
  · exact le_rfl

theorem p_le (hZT : Z < T) (hT : T ≤ n) (first : Bool) (Q L m R : ℕ) (S : ℕ → ℕ) :
    p true first Q n Z T L m R S ≤ p false first Q n Z T L m R S := by
  unfold p
  refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (count_le hZT hT Q L S _ j) (Eliminate.cost_nonneg ..)

end CST2.RankCutoff
#print axioms CST2.RankCutoff.subset
#print axioms CST2.RankCutoff.count_le
#print axioms CST2.RankCutoff.p_le
