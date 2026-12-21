import V16TailTap
import V16Races
import Mathlib.Data.Finset.Powerset

/-! Union over all small zero certificates. A nonzero scalar message with
too many zeros has a witness consisting of exactly Z + 1 row indices.
For a fixed witness only its selected rows are charged. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Tail
open ProductAverage
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

variable {F : Type} [Field F] [Fintype F] {n : ℕ} [NeZero n]

theorem message (a : Fin n → F) (ha : Function.Injective a) {k : ℕ}
    (x : Fin k → F) (d Z : ℕ) :
    prob (fun w : Tape F n d => x ≠ 0 ∧ Z < (CodeRank.zeros (matrix k a w) x).card) ≤
      (n.choose (Z+1):ℚ) *
        (1/(Fintype.card F:ℚ) + (((k-1:ℕ):ℚ)/n)^d)^(Z+1) := by
  by_cases hx : x = 0
  · simp only [hx,ne_eq,not_true_eq_false,false_and,prob,filter_false,card_empty,
      Nat.cast_zero,zero_div]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) _)
  let sets := powersetCard (Z+1) (univ : Finset (Fin n))
  let P := fun r : Row F n d => mixed a x r = 0
  have hc : sets.card = n.choose (Z+1) := by
    rw [show sets = _ from rfl,card_powersetCard,card_univ,Fintype.card_fin]
  rw [← hc]
  refine V16Races.family sets _ (fun s w => ∀ i ∈ s, P (w i)) _ ?_ ?_
  · intro w hw
    obtain ⟨s,hs,hc'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hw.2)
    refine ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hc'⟩,?_⟩
    intro i hi
    have hz := CodeRank.mem_zeros.mp (hs hi)
    rw [encode] at hz
    exact hz
  · intro s hs
    refine (V16Races.hits s P).trans ?_
    rw [(mem_powersetCard.mp hs).2]
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (tap a ha x hx d) _

/-- The only hypothesis on the mother evaluation points is injectivity.
The event and its probability are both computed on the actual matrix. -/
theorem scalar (a : Fin n → F) (ha : Function.Injective a) (k d Z : ℕ) :
    prob (fun w : Tape F n d => ¬ CodeRank.scalarZeros (matrix k a w) Z) ≤
      rate (Fintype.card F) k n d Z := by
  have hc : ((univ : Finset (Fin k → F)).card : ℚ) = (Fintype.card F:ℚ)^k := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [rate_eq,mul_assoc,← hc]
  refine V16Races.family univ _
    (fun x w => x ≠ 0 ∧ Z < (CodeRank.zeros (matrix k a w) x).card) _ ?_
    (fun x _ => message a ha x d Z)
  intro w hw
  by_contra hc'
  apply hw
  exact fun x hx => le_of_not_gt fun h => hc' ⟨x,mem_univ _,hx,h⟩

end CST2.V16Tail
