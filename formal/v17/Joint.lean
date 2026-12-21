import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! A two-stage finite union bound. The second-stage event may depend
arbitrarily on the outcome of the first stage. -/

open Finset
open scoped Classical
noncomputable section
namespace CST2

variable {Z W : Type} [Fintype Z] [Fintype W]

def jointBad (good : Z → Prop) (B : Z → Finset W) : Finset (Z × W) :=
  univ.filter fun x : Z × W => ¬ good x.1 ∨ x.2 ∈ B x.1

@[simp] theorem mem_jointBad {good : Z → Prop} {B : Z → Finset W} {x : Z × W} :
    x ∈ jointBad good B ↔ ¬ good x.1 ∨ x.2 ∈ B x.1 := by
  simp [jointBad]

/-- Charge the entire second sample space for a bad first outcome.
For a good first outcome, use its own second-stage bound. -/
theorem joint_bound (good : Z → Prop) (B : Z → Finset W) {u v t r : ℕ}
    (ha : u * (univ.filter fun z => ¬ good z).card ≤ t * Fintype.card Z)
    (hb : ∀ z, good z → v * (B z).card ≤ r * Fintype.card W) :
    u * v * (jointBad good B).card ≤ (t*v + r*u)*Fintype.card (Z × W) := by
  let bad := univ.filter fun z => ¬ good z
  let ok := univ.filter good
  let fiber := fun z => (B z).image (Prod.mk z)
  have hsub : jointBad good B ⊆ (bad ×ˢ univ) ∪ ok.biUnion fiber := by
    rintro ⟨z,w⟩ h
    by_cases hz : good z
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,hz⟩,
        mem_image.mpr ⟨w, (mem_jointBad.mp h).resolve_left (not_not.mpr hz), rfl⟩⟩))
    · exact mem_union.mpr (.inl (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hz⟩, mem_univ _⟩))
  have hf : v * (ok.biUnion fiber).card ≤ Fintype.card Z * (r * Fintype.card W) := by
    apply le_trans (Nat.mul_le_mul_left v card_biUnion_le)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _z ∈ ok, r * Fintype.card W := by
        exact sum_le_sum (fun z hz => (Nat.mul_le_mul_left v card_image_le).trans
          (hb z (mem_filter.mp hz).2))
      _ = ok.card * (r * Fintype.card W) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product, card_univ] at hc
  rw [Fintype.card_prod]
  apply le_trans (Nat.mul_le_mul_left (u*v) hc)
  calc
    _ = u * bad.card * (v * Fintype.card W) + u * (v * (ok.biUnion fiber).card) := by ring
    _ ≤ t * Fintype.card Z * (v * Fintype.card W) +
        u * (Fintype.card Z * (r * Fintype.card W)) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_left u hf)
    _ = _ := by ring

end CST2

#print axioms CST2.mem_jointBad
#print axioms CST2.joint_bound
