import Filtration
import Mathlib.Data.Fintype.Prod

/-!
Appendix A.3 to A.4. X is the tuple of all draws other than the
direction seeds Y. The entry space is uniform on X × Y through e.
A uniform bound on every Y-slice therefore bounds the entry event.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ProductAverage

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y]

def prob (A : Ω → Prop) : ℚ :=
  ((univ.filter A).card : ℚ) / Fintype.card Ω

omit [Fintype Y] in
/-- An upper bound by the sizes of covering sets, one per fixed history. -/
theorem count (e : Ω ≃ X × Y) (A : Ω → Prop) (B : X → Finset Y)
    (h : ∀ x y, A (e.symm (x,y)) → y ∈ B x) :
    (univ.filter A).card ≤ ∑ x, (B x).card := by
  let fiber := fun x => (B x).image (Prod.mk x)
  have he : Set.MapsTo e (univ.filter A : Finset Ω) (univ.biUnion fiber) := by
    intro w hw
    have ha := (mem_filter.mp hw).2
    have hB : (e w).2 ∈ B (e w).1 := by
      apply h
      simpa using ha
    exact mem_biUnion.mpr ⟨(e w).1,mem_univ _,mem_image.mpr ⟨(e w).2,hB,rfl⟩⟩
  exact (card_le_card_of_injOn e he e.injective.injOn).trans
    (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))

variable [Nonempty X] [Nonempty Y]

theorem average (e : Ω ≃ X × Y) (A : Ω → Prop) (B : X → Finset Y) (p : ℚ)
    (h : ∀ x y, A (e.symm (x,y)) → y ∈ B x)
    (hB : ∀ x, ((B x).card : ℚ) ≤ p * Fintype.card Y) :
    prob A ≤ p := by
  have hp : (0 : ℚ) < Fintype.card Ω := by
    rw [Fintype.card_congr e]
    exact Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  refine (Nat.cast_le.mpr (count e A B h)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _x : X, p * Fintype.card Y := sum_le_sum (fun x _ => hB x)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_congr e,Fintype.card_prod,
        Nat.cast_mul,mul_left_comm]

theorem pointwise (e : Ω ≃ X × Y) (A : Ω → Prop) (p : ℚ)
    (hB : ∀ x, prob (fun y => A (e.symm (x,y))) ≤ p) :
    prob A ≤ p := by
  apply average e A (fun x => univ.filter (fun y => A (e.symm (x,y)))) p
  · exact fun _ _ h => mem_filter.mpr ⟨mem_univ _,h⟩
  · exact fun x => (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp (hB x)

end CST2.ProductAverage
#print axioms CST2.ProductAverage.count
#print axioms CST2.ProductAverage.average
#print axioms CST2.ProductAverage.pointwise
