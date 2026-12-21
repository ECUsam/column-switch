import LiftCore

/-! Finite counting on an arbitrary nonempty set of independent coefficients.
One additional term has coefficient one. For the parent event the pivot
may be any nonzero error. For off-line records the anchor itself is a pivot. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Lift
variable {K U C : Type} [Field K] [Fintype K] [Fintype C]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

def test (W : Submodule K U) (A : U) (B : C → U) :
    Finset ((U →ₗ[K] K) × (C → K)) :=
  ((ann K W) ×ˢ univ).filter fun t => t.1 A + ∑ j, t.2 j * t.1 (B j) = 0

theorem test_cost {W : Submodule K U} {A : U} {B : C → U} (star : C)
    (h : A ∉ W ∨ ∃ i, B i ∉ W) :
    Fintype.card K * (test W A B).card ≤
      2 * (ann K W).card * Fintype.card (C → K) := by
  have pivot : ∃ i, B i ∉ W ∨ (A ∉ W ∧ ∀ j, B j ∈ W) := by
    by_cases ex : ∃ i, B i ∉ W
    · obtain ⟨i,hi⟩ := ex
      exact ⟨i,.inl hi⟩
    · exact ⟨star,.inr ⟨h.resolve_right ex, fun j => by_contra (fun hj => ex ⟨j,hj⟩)⟩⟩
  obtain ⟨i,hi⟩ := pivot
  let other := fun a : C → K => A + ∑ j ∈ univ.erase i, a j • B j
  have hoff (a : C → K) : other a ∉ W ∨ B i ∉ W := by
    rcases hi with hb|⟨ha,hb⟩
    · exact .inr hb
    left
    have hv : ∑ j ∈ univ.erase i, a j • B j ∈ W :=
      W.sum_mem fun j _ => W.smul_mem (a j) (hb j)
    exact fun hm => ha (by simpa [other] using W.sub_mem hm hv)
  let slice := fun a : C → K => (rowTest W (other a) (B i)).image fun z =>
    ((z.1, Function.update a i z.2), a i)
  have hs : (test W A B) ×ˢ (univ : Finset K) ⊆ univ.biUnion slice := by
    rintro ⟨⟨p,a⟩,u⟩ ht
    obtain ⟨hm, he⟩ := mem_filter.mp (mem_product.mp ht).1
    refine mem_biUnion.mpr ⟨Function.update a i u, mem_univ _,
      mem_image.mpr ⟨(p, a i), ?_, ?_⟩⟩
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hm).1,mem_univ _⟩, ?_⟩
      change p (other (Function.update a i u)) + a i * p (B i) = 0
      change p A + ∑ j, a j * p (B j) = 0 at he
      simp only [other, map_add, map_sum, map_smul, smul_eq_mul]
      rw [add_assoc, ← he]
      congr 1
      rw [← sum_erase_add _ _ (mem_univ i)]
      congr 1
      refine sum_congr rfl (fun j hj => ?_)
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    · dsimp only
      apply Prod.ext
      · refine Prod.ext rfl ?_
        funext j
        by_cases hj : j = i <;> simp [hj]
      · simp
  have hc := (card_le_card hs).trans card_biUnion_le
  rw [card_product,card_univ,Nat.mul_comm] at hc
  refine hc.trans ?_
  calc
    _ ≤ ∑ _a : C → K, 2 * (ann K W).card := by
      apply sum_le_sum
      intro a _
      exact card_image_le.trans (rowTest_bound (hoff a))
    _ = _ := by simp [Nat.mul_comm]

end CST2.Lift

#print axioms CST2.Lift.test_cost
