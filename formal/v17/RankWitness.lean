import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-! An independent tuple of length j in a rank-at-most-j set spans the
entire set. Its ordinary projections span exactly the ordinary images. -/
open Module
namespace CST2.Greedy

variable {E P V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem ranks (v : P → V) (u : P → V × V) (hf : ∀ x, (u x).1 = v x)
    {t : Finset P} {j : ℕ} (w : Fin j → P) (hw : ∀ i, w i ∈ t)
    (hi : LinearIndependent E (u ∘ w))
    (h : finrank E (Submodule.span E (u '' (t : Set P))) ≤ j) :
    finrank E (Submodule.span E (u '' (t : Set P))) = j ∧
    finrank E (Submodule.span E (Set.range (v ∘ w))) =
      finrank E (Submodule.span E (v '' (t : Set P))) := by
  have hsub : Submodule.span E (Set.range (u ∘ w)) ≤
      Submodule.span E (u '' (t : Set P)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨w i,hw i,rfl⟩
  have he : finrank E (Submodule.span E (Set.range (u ∘ w))) = j :=
    (finrank_span_eq_card hi).trans (Fintype.card_fin _)
  have hsame := Submodule.eq_of_le_of_finrank_le hsub (h.trans he.ge)
  refine ⟨hsame ▸ he,?_⟩
  suffices hs : Submodule.span E (Set.range (v ∘ w)) =
      Submodule.span E (v '' (t : Set P)) by rw [hs]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨w i,hw i,rfl⟩
  · let π := LinearMap.fst E V V
    have hp : Submodule.span E (u '' (t : Set P)) ≤
        Submodule.comap π (Submodule.span E (Set.range (v ∘ w))) := by
      rw [← hsame]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (u (w i)).1 ∈ Submodule.span E (Set.range (v ∘ w))
      rw [hf]
      exact Submodule.subset_span (Set.mem_range_self i)
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [← hf]
    exact hp (Submodule.subset_span ⟨x,hx,rfl⟩)

end CST2.Greedy
#print axioms CST2.Greedy.ranks
