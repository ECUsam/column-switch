import Interleaving
import Mathlib.LinearAlgebra.StdBasis

/-! Sections 3.1, C and E.3. Model the generator by its actual rows.
Messages are arrays of symbols in a finite-dimensional vector space.
A partial center has one presence predicate shared by its components.
No independence or chronology hypothesis is imposed on the center. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.CodeProject
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {F I J U : Type} [Field F] [Fintype J] [AddCommGroup U] [Module F U]

def encode (D : I → J → F) (x : J → U) (i : I) : U :=
  ∑ j, D i j • x j

theorem commutes (D : I → J → F) (x : J → U) (p : U →ₗ[F] F) :
    encode D (p ∘ x) = p ∘ encode D x := by
  funext i
  simp only [Function.comp_apply,encode,map_sum,map_smul]

variable [Fintype I]

def hits (D : I → J → F) (present : I → Prop) (y : I → U) (x : J → U) : Finset I :=
  univ.filter fun i => present i ∧ encode D x i = y i

def candidates [Fintype U] (D : I → J → F) (present : I → Prop) (y : I → U)
    (T : ℕ) : Finset (J → U) :=
  univ.filter fun x => T ≤ (hits D present y x).card

theorem mem_hits {D : I → J → F} {present : I → Prop} {y : I → U}
    {x : J → U} {i : I} :
    i ∈ hits D present y x ↔ present i ∧ encode D x i = y i := by
  simp only [hits,mem_filter,mem_univ,true_and]

theorem mem_candidates [Fintype U] {D : I → J → F} {present : I → Prop}
    {y : I → U} {x : J → U} {T : ℕ} :
    x ∈ candidates D present y T ↔ T ≤ (hits D present y x).card := by
  simp only [candidates,mem_filter,mem_univ,true_and]

theorem preserves (D : I → J → F) (present : I → Prop) (y : I → U)
    (x : J → U) (p : U →ₗ[F] F) :
    hits D present y x ⊆ hits D (fun _ => True) (p ∘ y) (p ∘ x) := by
  intro i hi
  refine mem_hits.mpr ⟨trivial,?_⟩
  rw [commutes]
  exact congrArg p (mem_filter.mp hi).2.2

/-- Identify a message with the linear evaluation map on a row. -/
def asMap (F : Type) [Field F] (J U : Type) [Fintype J] [AddCommGroup U]
    [Module F U] : (J → U) ≃ ((J → F) →ₗ[F] U) :=
  ((Pi.basisFun F J).constr F (M' := U)).toEquiv

theorem asMap_eval (x : J → U) (d : J → F) :
    asMap F J U x d = ∑ j, d j • x j := by
  change ((Pi.basisFun F J).constr F x) d = _
  simp [Basis.constr_apply_fintype]

theorem asMap_comp (p : U →ₗ[F] F) (x : J → U) :
    p.comp (asMap F J U x) = asMap F J F (p ∘ x) := by
  ext d
  simp only [LinearMap.comp_apply,asMap_eval,map_sum,map_smul,Function.comp_apply]

variable [Fintype F] [FiniteDimensional F U]

/-- The exact pair count suffices. This observation is shared by every
message coordinate, received symbol and interleaved component. -/
theorem separate (S : Finset (J → U)) (hq : S.card.choose 2 < Fintype.card F) :
    ∃ p : U →ₗ[F] F, Set.InjOn (fun x : J → U => p ∘ x) ↑S := by
  let e := asMap F J U
  have he : (S.image e).card = S.card := card_image_of_injective _ e.injective
  obtain ⟨p,hp⟩ := separating_observation (S.image e) (by rw [he];exact hq)
  refine ⟨p,?_⟩
  intro x hx z hz h
  apply e.injective
  apply hp (mem_image_of_mem e hx) (mem_image_of_mem e hz)
  change p.comp (asMap F J U x) = p.comp (asMap F J U z)
  rw [asMap_comp,asMap_comp]
  exact congrArg (asMap F J F) h

def scalarList (D : I → J → F) (T L : ℕ) : Prop :=
  ∀ y : I → F, (candidates D (fun _ => True) y T).card < L

variable {D : I → J → F} {T L : ℕ}

theorem any_list (h : scalarList D T L) (hq : L.choose 2 < Fintype.card F)
    (present : I → Prop) (y : I → U) (S : Finset (J → U))
    (good : ∀ x ∈ S, T ≤ (hits D present y x).card) :
    S.card < L := by
  by_contra! hs
  obtain ⟨B,hB,hc⟩ := exists_subset_card_eq hs
  obtain ⟨p,hp⟩ := separate (F:=F) B (by rw [hc];exact hq)
  have sub : B.image (fun x => p ∘ x) ⊆ candidates D (fun _ => True) (p ∘ y) T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(good x (hB hx)).trans
      (card_le_card (preserves D present y x p))⟩
  have lt := (card_le_card sub).trans_lt (h (p ∘ y))
  rw [card_image_of_injOn hp,hc] at lt
  exact (Nat.lt_irrefl L) lt

theorem list_strict [Fintype U] (h : scalarList D T L) (hq : L.choose 2 < Fintype.card F)
    (present : I → Prop) (y : I → U) :
    (candidates D present y T).card < L :=
  any_list h hq present y _ fun _ hx => (mem_filter.mp hx).2

end CST2.CodeProject
#print axioms CST2.CodeProject.commutes
#print axioms CST2.CodeProject.mem_hits
#print axioms CST2.CodeProject.mem_candidates
#print axioms CST2.CodeProject.preserves
#print axioms CST2.CodeProject.asMap_eval
#print axioms CST2.CodeProject.asMap_comp
#print axioms CST2.CodeProject.separate
#print axioms CST2.CodeProject.any_list
#print axioms CST2.CodeProject.list_strict
