import SharpEntry
import AppendixA3

/-! The improved direction estimate can be used with all existing
certificates. The rank sieve and threshold schedule stay fixed in the
comparison. No strict improvement is required at each witness size. -/
open Finset
namespace CST2.DirectionCompare

theorem cost_le (Q m k : ℕ) : SharpFit.cost Q m k ≤ Eliminate.cost Q m k := by
  unfold SharpFit.cost Eliminate.cost
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  rw [← Nat.cast_pow, ← Nat.cast_prod]
  apply Nat.cast_le.mpr
  have h : (m+1)^k = ∏ _i ∈ range k, (m+1 : ℕ) := by simp
  rw [h]
  exact prod_le_prod (fun i _ => by omega)

theorem count_nonneg (strong : Bool) (Q n Z T L : ℕ) (S : ℕ → ℕ) (J j : ℕ)
    (hZT : Z < T) (hT : T ≤ n) :
    0 ≤ Witness.count strong Q n L (Retain.rate n Z T) S J j := by
  have hc := zero_le_one.trans (Retain.rate_one_le hZT hT)
  unfold Witness.count
  split
  · refine sum_nonneg fun d _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) ?_
    exact pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hc _)) _
  · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _

theorem budget_le (strong packed : Bool) (Q n Z T L m R k i : ℕ)
    (hZT : Z < T) (hT : T ≤ n) :
    SharpEntry.budget strong packed Q n Z T L m R k i ≤
      AppendixA3.budget strong packed Q n Z T L m R k i := by
  unfold SharpEntry.budget AppendixA3.budget SharpFit.p SingleReply.p
  refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (cost_le ..) (count_nonneg _ _ _ _ _ _ _ _ j hZT hT)

theorem weighted_le (strong packed : Bool) (Q n Z T L m R k i : ℕ)
    (hZT : Z < T) (hT : T ≤ n) :
    SharpEntry.budget strong packed Q n Z T L m R k i / (∏ j ∈ Ioc 0 (i+1), Charges.δ j) ≤
      AppendixA3.budget strong packed Q n Z T L m R k i / (∏ j ∈ Ioc 0 (i+1), Charges.δ j) :=
  div_le_div_of_nonneg_right (budget_le strong packed Q n Z T L m R k i hZT hT)
    (prod_nonneg fun j _ => (Charges.δ_pos j).le)

theorem initial_le (strong packed : Bool) (Q n Z T L m R k : ℕ)
    (hZT : Z < T) (hT : T ≤ n) :
    PrefixBudget.initialCost (SharpEntry.budget strong packed Q n Z T L m R k) ≤
      PrefixBudget.initialCost (AppendixA3.budget strong packed Q n Z T L m R k) :=
  sum_le_sum fun i _ => weighted_le strong packed Q n Z T L m R k i hZT hT

theorem transfer (strong packed : Bool) (Q n Z T L m R k : ℕ)
    (hZT : Z < T) (hT : T ≤ n) {w : PrefixBudget.Caps}
    (h : PrefixBudget.Fits (AppendixA3.budget strong packed Q n Z T L m R k) w) :
    PrefixBudget.Fits (SharpEntry.budget strong packed Q n Z T L m R k) w :=
  fun i hi => (weighted_le strong packed Q n Z T L m R k i hZT hT).trans (h i hi)

end CST2.DirectionCompare
#print axioms CST2.DirectionCompare.cost_le
#print axioms CST2.DirectionCompare.count_nonneg
#print axioms CST2.DirectionCompare.budget_le
#print axioms CST2.DirectionCompare.weighted_le
#print axioms CST2.DirectionCompare.initial_le
#print axioms CST2.DirectionCompare.transfer
