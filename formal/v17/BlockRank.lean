import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Appendix D. Complete the forced zeros to b seed rows. Recording
the remaining outputs on that completion determines each of the two
messages. Above b forced rows the nonzero-pair fiber is empty. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockRank
set_option maxHeartbeats 1400000
variable {F M J : Type} [Field F] [AddCommGroup M] [Module F M] {b : ℕ}
  (E : M →ₗ[F] (J → F))

theorem recover {B S : Finset J}
    (inj : ∀ x : M, (∀ i ∈ B, E x i = 0) → x = 0)
    {x y : M} (hx : ∀ i ∈ S, E x i = 0) (hy : ∀ i ∈ S, E y i = 0)
    (he : ∀ i ∈ B \ S, E x i = E y i) : x = y := by
  apply sub_eq_zero.mp
  apply inj
  intro i hi
  rw [map_sub,Pi.sub_apply,sub_eq_zero]
  by_cases hs : i ∈ S
  · rw [hx i hs,hy i hs]
  · exact he i (mem_sdiff.mpr ⟨hi,hs⟩)

variable [Fintype M] [Fintype F] [Fintype J]

theorem count (hb : b ≤ Fintype.card J)
    (injective : ∀ B : Finset J, B.card = b → ∀ x : M, (∀ i ∈ B, E x i = 0) → x = 0)
    (S : Finset J) :
    (univ.filter fun p : M × M => p ≠ 0 ∧ ∀ i ∈ S, E p.1 i = 0 ∧ E p.2 i = 0).card *
      (Fintype.card F)^(2*S.card) ≤ (Fintype.card F)^(2*b) := by
  let W := univ.filter fun p : M × M => p ≠ 0 ∧ ∀ i ∈ S, E p.1 i = 0 ∧ E p.2 i = 0
  change W.card * _ ≤ _
  by_cases h : S.card ≤ b
  · obtain ⟨B,sub,_,hc⟩ := exists_subsuperset_card_eq (subset_univ S) h
      (show b ≤ (univ : Finset J).card by rwa [card_univ])
    let R := B \ S
    let f : M × M → (R → F) × (R → F) := fun p =>
      (fun i => E p.1 i.val,fun i => E p.2 i.val)
    have hi : Set.InjOn f ↑W := by
      intro p hp q hq he
      have zp := (mem_filter.mp hp).2.2
      have zq := (mem_filter.mp hq).2.2
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact Prod.ext (recover E (S:=S) (injective B hc)
        (fun i hm => (zp i hm).1) (fun i hm => (zq i hm).1)
        (fun i hm => congrFun h₁ ⟨i,hm⟩))
        (recover E (S:=S) (injective B hc)
        (fun i hm => (zp i hm).2) (fun i hm => (zq i hm).2)
        (fun i hm => congrFun h₂ ⟨i,hm⟩))
    have hu := card_le_univ (W.image f)
    rw [card_image_of_injOn hi,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe] at hu
    refine le_trans (Nat.mul_le_mul_right _ hu) (le_of_eq ?_)
    have hc' : R.card + S.card = b := (card_sdiff_add_card_eq_card sub).trans hc
    rw [← pow_add,← pow_add]
    congr 1
    omega
  · obtain ⟨B,sub,hc⟩ := exists_subset_card_eq (show b ≤ S.card by omega)
    have he : W = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨ne,z⟩ := (mem_filter.mp hp).2
      exact ne (Prod.ext (injective B hc p.1 (fun i hi => (z i (sub hi)).1))
        (injective B hc p.2 (fun i hi => (z i (sub hi)).2)))
    rw [he,card_empty,zero_mul]
    exact Nat.zero_le _

end CST2.BlockRank
#print axioms CST2.BlockRank.recover
#print axioms CST2.BlockRank.count
