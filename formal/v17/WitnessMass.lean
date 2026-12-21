import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! A.3. Count pairs of a random tape and an ordered witness.
The same witness can work for many replies on one tape. It is counted
only once on that tape. All bounds use exact rational arithmetic. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.WitnessMass

def denom (S : ℕ → ℕ) (j : ℕ) : ℕ := ∏ v ∈ range j, (S j - S v)

theorem denom_pos {S : ℕ → ℕ} {j J : ℕ}
    (hs : StrictMonoOn S (Set.Iic J)) (hj : j ≤ J) :
    0 < denom S j := by
  apply prod_pos
  intro i hi
  have he := mem_range.mp hi
  exact Nat.sub_pos_of_lt (hs (he.le.trans hj) hj he)

variable {Ω : Type} [Fintype Ω]

theorem pairs {W : Type} (A : Finset W) (linked : Ω → W → Prop)
    (L : ℕ) (hl : 0 < L) (N F : ℚ) (hN : (A.card : ℚ) ≤ N) (hf : 0 ≤ F)
    (hp : ∀ w ∈ A, ((univ.filter fun z => linked z w).card : ℚ) ≤ F * Fintype.card Ω) :
    ((univ.filter fun z => L ≤ (A.filter (linked z)).card).card : ℚ) ≤
      N * F / L * Fintype.card Ω := by
  let B := univ.filter fun z => L ≤ (A.filter (linked z)).card
  have hsum : B.card * L ≤ ∑ w ∈ A, (univ.filter fun z => linked z w).card := by
    calc
      _ = ∑ _z ∈ B, L := by simp
      _ ≤ ∑ z ∈ B, (A.filter (linked z)).card :=
        sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ ∑ z : Ω, (A.filter (linked z)).card :=
        sum_le_sum_of_subset (subset_univ _)
      _ = _ := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
  change (B.card : ℚ) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hl)]
  calc
    _ ≤ ∑ w ∈ A, ((univ.filter fun z => linked z w).card : ℚ) := by exact_mod_cast hsum
    _ ≤ ∑ _w ∈ A, F * Fintype.card Ω := sum_le_sum hp
    _ = (A.card:ℚ) * (F * Fintype.card Ω) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (F * Fintype.card Ω) := mul_le_mul_of_nonneg_right hN
      (mul_nonneg hf (Nat.cast_nonneg _))
    _ = _ := by ring

/-- The witness shape depends on j. A single union bound over j suffices. -/
theorem bound {W : ℕ → Type} (A : ∀ j, Finset (W j)) (linked : ∀ j, Ω → W j → Prop)
    (J : ℕ) (S : ℕ → ℕ) (hs : StrictMonoOn S (Set.Iic J))
    (N F : ℕ → ℚ) (bad : Finset Ω)
    (hc : ∀ z ∈ bad, ∃ j ∈ Icc 2 J, denom S j ≤ ((A j).filter (linked j z)).card)
    (hn : ∀ j ∈ Icc 2 J, ((A j).card : ℚ) ≤ N j)
    (hf : ∀ j ∈ Icc 2 J, 0 ≤ F j)
    (hp : ∀ j ∈ Icc 2 J, ∀ w ∈ A j,
      ((univ.filter fun z => linked j z w).card : ℚ) ≤ F j * Fintype.card Ω) :
    (bad.card : ℚ) ≤ (∑ j ∈ Icc 2 J, N j * F j / denom S j) * Fintype.card Ω := by
  let U := fun j => univ.filter fun z => denom S j ≤ ((A j).filter (linked j z)).card
  have h : bad ⊆ (Icc 2 J).biUnion U := by
    intro z hz
    obtain ⟨j,hj,hc'⟩ := hc z hz
    exact mem_biUnion.mpr ⟨j,hj, mem_filter.mpr ⟨mem_univ _,hc'⟩⟩
  have hb : bad.card ≤ ∑ j ∈ Icc 2 J, (U j).card :=
    (card_le_card h).trans card_biUnion_le
  rw [sum_mul]
  refine (show (bad.card : ℚ) ≤ ∑ j ∈ Icc 2 J, ((U j).card:ℚ) by exact_mod_cast hb).trans ?_
  exact sum_le_sum fun j hj => pairs (A j) (linked j) _ (denom_pos hs (mem_Icc.mp hj).2)
    _ _ (hn j hj) (hf j hj) (hp j hj)

end CST2.WitnessMass
#print axioms CST2.WitnessMass.denom_pos
#print axioms CST2.WitnessMass.pairs
#print axioms CST2.WitnessMass.bound
