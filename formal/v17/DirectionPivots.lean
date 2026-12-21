import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin

/-! Appendix A.2. Rightmost pivots by restricting the row space to
its possible leading positions. No echelon algorithm is required. -/
open Module Finset
namespace CST2.DirectionPivots

variable {E : Type} [Field E] {m k : ℕ}

/-- Choose k different leading positions of linear combinations of the
rows of a surjective matrix. The functionals depend only on the matrix. -/
theorem pivots (A : (Fin m → E) →ₗ[E] (Fin k → E)) (hA : Function.Surjective A) :
    ∃ (p : Fin k → Fin m) (u : Fin k → ((Fin k → E) →ₗ[E] E)),
      Function.Injective p ∧ (∀ j, u j (A (Pi.single (p j) 1)) ≠ 0) ∧
      ∀ j i, p j < i → u j (A (Pi.single i 1)) = 0 := by
  classical
  let c := fun i : Fin m => A (Pi.single i 1)
  let P := {j : Fin m // ∃ f : Dual E (Fin k → E),
    f (c j) ≠ 0 ∧ ∀ i, j < i → f (c i) = 0}
  let M : Dual E (Fin k → E) →ₗ[E] (P → E) :=
    { toFun := fun f j => f (c j.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective M := by
    intro f g eq
    have hrow : f.comp A = g.comp A := by
      apply (Pi.basisFun E (Fin m)).ext
      intro i
      rw [Pi.basisFun_apply]
      change f (c i) = g (c i)
      by_contra hi
      let S := univ.filter fun l => f (c l) ≠ g (c l)
      have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      let j := S.max' hn
      have hj : f (c j) ≠ g (c j) := (mem_filter.mp (max'_mem _ hn)).2
      have hp : ∃ ℓ : Dual E (Fin k → E),
          ℓ (c j) ≠ 0 ∧ ∀ l, j < l → ℓ (c l) = 0 := by
        refine ⟨f-g,sub_ne_zero.mpr hj,?_⟩
        intro l hl
        apply sub_eq_zero.mpr
        by_contra hne
        exact (not_le_of_gt hl) (le_max' S l (mem_filter.mpr ⟨mem_univ _,hne⟩))
      exact hj (congrFun eq (⟨j,hp⟩ : P))
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := hA v
    exact LinearMap.congr_fun hrow x
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq, finrank_pi, finrank_pi] at bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  choose u hu hz using fun j : Fin k => (e j).property
  exact ⟨fun j => (e j).val,u,Subtype.val_injective.comp e.injective,hu,hz⟩

/-- Order the leading positions in reverse to pair the largest pivot
with the lowest seed exponent. -/
theorem ordered_pivots (A : (Fin m → E) →ₗ[E] (Fin k → E)) (hA : Function.Surjective A) :
    ∃ (p : Fin k → Fin m) (u : Fin k → ((Fin k → E) →ₗ[E] E)),
      StrictAnti p ∧ (∀ j, u j (A (Pi.single (p j) 1)) ≠ 0) ∧
      ∀ j i, p j < i → u j (A (Pi.single i 1)) = 0 := by
  obtain ⟨p,u,hinj,hn,hz⟩ := pivots A hA
  let S := univ.image p
  have hs : S.card = k := by
    rw [show S = univ.image p from rfl, card_image_of_injective _ hinj, card_univ,
      Fintype.card_fin]
  let q := fun j : Fin k => S.orderEmbOfFin hs j.rev
  have hq : StrictAnti q := fun _ _ h =>
    (S.orderEmbOfFin hs).strictMono (Fin.rev_lt_rev.mpr h)
  have hex (j : Fin k) : ∃ i, p i = q j := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (show q j ∈ univ.image p from
      S.orderEmbOfFin_mem hs j.rev)
    exact ⟨i,hi⟩
  choose f hf using hex
  refine ⟨q,fun j => u (f j),hq,?_,?_⟩
  · intro j
    rw [← hf j]
    exact hn (f j)
  · intro j i hi
    exact hz (f j) i (by rwa [hf j])

theorem degree {p : Fin k → Fin m} (hp : StrictAnti p) (j : Fin k) :
    (p j).val + j.val + 2 ≤ m+1 := by
  obtain ⟨i,hi⟩ := j
  change (p ⟨i,hi⟩).val + i + 2 ≤ m+1
  induction i with
  | zero =>
    have := (p ⟨0,hi⟩).isLt
    omega
  | succ i ih =>
    have hi' : i < k := by omega
    have h := hp (show (⟨i,hi'⟩ : Fin k) < ⟨i+1,hi⟩ from Nat.lt_succ_self _)
    specialize ih hi'
    omega

end CST2.DirectionPivots
#print axioms CST2.DirectionPivots.pivots
#print axioms CST2.DirectionPivots.ordered_pivots
#print axioms CST2.DirectionPivots.degree
