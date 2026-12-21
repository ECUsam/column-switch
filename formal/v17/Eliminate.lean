import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Appendix A.3. Eliminate the free reply subspace. Direction is the
explicit A.2 premise. Surjectivity expresses full row rank. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Eliminate

variable {E : Type} [Field E] {m R j a : ℕ}

def H (m : ℕ) (z : Fin R → E) (l : Fin m) := ∑ i : Fin R, z i ^ (l.val + i.val + 2)

def cost (Q m k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, ((m+i+1 : ℕ) : ℚ))/(Q : ℚ)^k

def Direction (E : Type) [Field E] [Fintype E] (m R : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ R → ∀ A : (Fin m → E) →ₗ[E] (Fin k → E),
    Function.Surjective A → ∀ (B : (Fin R → E) →ₗ[E] (Fin k → E)) (b : Fin k → E),
      ((univ.filter fun z => A (H m z) + B z = b).card : ℚ) ≤
        cost (Fintype.card E) m k * Fintype.card (Fin R → E)

theorem cost_nonneg (Q m k : ℕ) : 0 ≤ cost Q m k :=
  div_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- Restriction to any first k basis coordinates is onto. -/
theorem onto_coords {V : Type} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {k : ℕ} (hk : k ≤ finrank E V) :
    ∃ L : V →ₗ[E] (Fin k → E), Function.Surjective L := by
  let b := (finBasis E V).equivFun
  let prune : (Fin (finrank E V) → E) →ₗ[E] (Fin k → E) :=
    { toFun := fun x i => x (Fin.castLE hk i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨prune.comp b.toLinearMap, ?_⟩
  intro x
  let y := Function.extend (Fin.castLE hk) x (fun _ => 0)
  refine ⟨b.symm y, ?_⟩
  change prune (b (b.symm y)) = x
  rw [b.apply_symm_apply]
  funext i
  change Function.extend (Fin.castLE hk) x (fun _ => 0) (Fin.castLE hk i) = x i
  exact (Fin.castLE_injective hk).extend_apply x (fun _ => 0) i

/-- A surjective linear projection kills all free columns. Its restriction
to the direction coefficients is still surjective by the span hypothesis. -/
theorem eliminate (G : (Fin m → E) →ₗ[E] (Fin j → E)) (F : Submodule E (Fin j → E))
    (hf : finrank E F ≤ a) (hfull : LinearMap.range G ⊔ F = ⊤) :
    ∃ L : (Fin j → E) →ₗ[E] (Fin (j-a) → E),
      Function.Surjective (L.comp G) ∧ ∀ v ∈ F, L v = 0 := by
  have hdim := F.finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  have hk : j-a ≤ finrank E ((Fin j → E) ⧸ F) := by omega
  obtain ⟨L,hL⟩ := onto_coords hk
  let A := L.comp F.mkQ
  have kill : ∀ v ∈ F, A v = 0 := by
    intro v hv
    have h : v ∈ LinearMap.ker F.mkQ := by rwa [Submodule.ker_mkQ]
    exact (congrArg L (LinearMap.mem_ker.mp h)).trans (map_zero L)
  refine ⟨A, ?_, kill⟩
  intro b
  obtain ⟨u, hu⟩ := hL b
  obtain ⟨v, rfl⟩ := F.mkQ_surjective u
  have hv : v ∈ LinearMap.range G ⊔ F := by rw [hfull]; trivial
  obtain ⟨_,⟨x,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  change A (G x + w) = b at hu
  rw [map_add, kill w hw, add_zero] at hu
  exact ⟨x,hu⟩
theorem bound [Fintype E] (dir : Direction E m R) (hj : j ≤ R+a)
    (G : (Fin m → E) →ₗ[E] (Fin j → E)) (F : Submodule E (Fin j → E))
    (hf : finrank E F ≤ a) (hfull : LinearMap.range G ⊔ F = ⊤)
    (B : (Fin R → E) →ₗ[E] (Fin j → E)) (b : Fin j → E)
    (S : Finset (Fin R → E))
    (hs : ∀ z ∈ S, G (H m z) + B z - b ∈ F) :
    (S.card : ℚ) ≤ cost (Fintype.card E) m (j-a) * Fintype.card (Fin R → E) := by
  by_cases hz : j-a = 0
  · rw [hz]
    simpa [cost] using (Nat.cast_le (α := ℚ)).mpr (card_le_univ S)
  obtain ⟨L,hL,hkill⟩ := eliminate G F hf hfull
  apply le_trans _ (dir (j-a) (by omega) (by omega)
    (L.comp G) hL (L.comp B) (L b))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have h := hkill _ (hs z hz)
  rw [map_sub, map_add, sub_eq_zero] at h
  exact h

end CST2.Eliminate
#print axioms CST2.Eliminate.cost_nonneg
#print axioms CST2.Eliminate.onto_coords
#print axioms CST2.Eliminate.eliminate
#print axioms CST2.Eliminate.bound
