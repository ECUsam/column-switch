import LiftCore
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Residual geometry of a rank-one record, Section 4.1.
Neither the witness nor the interpolation map depends on the challenge.
A nonzero residual over the base field also prevents interpolation
into any larger vector space under an injective linear embedding. -/
open Module Finset CST2.Lift
open scoped Classical
noncomputable section
namespace CST2.Residual

variable {F I M V K U : Type} [Field F] [Field K] [Module F K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module K U]
  [Fintype I] {D : I → M} {Y : I → V} {T L : ℕ} {s : Finset I} {j : I}
  {φ : Chart F K V U}

/-- The j-th standard vector minus the interpolating relation is in
the kernel of the restricted generator. -/
theorem residual_mem [Fintype F] [FiniteDimensional F M]
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hs : T ≤ s.card) (hj : j ∈ s) :
    Y j - rep F D Y s (D j) ∈ resid F D Y s := by
  obtain ⟨R,hr,he⟩ := rep_spec Y hL hq hs
  refine ⟨Finsupp.single (⟨j,hj⟩ : ↥s) 1 - R (D j), ?_, ?_⟩
  · have hR : pack F D s (R (D j)) = D j := LinearMap.congr_fun hr (D j)
    change pack F D s (Finsupp.single (⟨j,hj⟩ : ↥s) 1 - R (D j)) = 0
    rw [map_sub, hR]
    simp [pack,Finsupp.linearCombination_single]
  · rw [map_sub, he, LinearMap.comp_apply]
    simp [pack,Finsupp.linearCombination_single]

variable [FiniteDimensional F V]

/-- Each residual on a rank-one record is a multiple of the fixed direction. -/
theorem rank_one_residual [Fintype F] [FiniteDimensional F M]
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hs : s ∈ recordsOne φ D Y T) (hj : j ∈ s) :
    ∃ c : F, Y j - rep F D Y s (D j) = c • vector F D Y s := by
  obtain ⟨hf,hr⟩ := mem_filter.mp hs
  have hmem := residual_mem (Y := Y) hL hq (mem_filter.mp hf).2.1 hj
  have hv := vector_spec hr
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hr hv.1 hv.2] at hmem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c,hc.symm⟩

/-- Rank one persists under the chart embedding. -/
theorem direction_rank (hs : s ∈ recordsOne φ D Y T) :
    finrank K (direction φ D Y s) = 1 := by
  apply finrank_span_singleton
  intro hz
  exact (vector_spec (mem_filter.mp hs).2).2 (φ.emb.injective (hz.trans φ.zero.symm))

/-- An interpolant in the larger space would annihilate the whole residual
space under an injective map, contradicting its chosen nonzero vector. -/
theorem obstruction [Module F U] (hs : s ∈ recordsOne φ D Y T)
    (ι : V →ₗ[F] U) (hi : Function.Injective ι) (Z : M →ₗ[F] U) :
    ∃ j ∈ s, ι (Y j) ≠ Z (D j) := by
  by_contra! hall
  have hsup : s ⊆ supp D (ι ∘ Y) Z := fun j hj => mem_supp.mpr (hall j hj).symm
  have hv := vector_spec (mem_filter.mp hs).2
  have hk := LinearMap.mem_ker.mp (covers_kills hsup hv.1)
  exact hv.2 (hi (hk.trans (map_zero ι).symm))

/-- A residual column still belongs to the indicated line after embedding. -/
theorem extended_residual [Module F U] [IsScalarTower F K U]
    [Fintype F] [FiniteDimensional F M]
    (hL : ListBound F D T L) (hq : L < Fintype.card F)
    (hs : s ∈ recordsOne φ D Y T) (hj : j ∈ s)
    (ι : V →ₗ[F] U) (hi : ∀ v, ι v = φ.emb v) :
    ι (Y j) - ι (rep F D Y s (D j)) ∈ direction φ D Y s := by
  obtain ⟨c,hc⟩ := rank_one_residual hL hq hs hj
  rw [← map_sub, hc, map_smul, hi]
  apply Submodule.mem_span_singleton.mpr
  exact ⟨c • (1 : K), by rw [smul_assoc, one_smul]⟩

end CST2.Residual

#print axioms CST2.Residual.residual_mem
#print axioms CST2.Residual.rank_one_residual
#print axioms CST2.Residual.direction_rank
#print axioms CST2.Residual.obstruction
#print axioms CST2.Residual.extended_residual
