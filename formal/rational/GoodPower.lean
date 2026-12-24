import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Power multipliers over a finite field. A draw consists of two independent uniform
vectors (δ, ξ). The same reply may depend on both. We count draws directly.
-/

noncomputable section
open Finset Polynomial
namespace RationalSwitch.Good

variable {F : Type} [Field F] {r d : ℕ}

abbrev Draw (F : Type) (r : ℕ) := (Fin r → F) × (Fin r → F)
abbrev Checks (F : Type) [Field F] (r : ℕ) := Matrix (Fin r) (Fin r) F[X]

/-- The j-th column of the dual equations uses only δ j. -/
def specialize (W : Checks F r) (δ : Fin r → F) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => (W i j).eval (δ j)

/-- Polynomial in the j-th independent seed, after pairing with f. -/
def paired (W : Checks F r) (f : Fin r → F) (j : Fin r) : F[X] :=
  ∑ i, W i j * C (f i)

theorem specialize_transpose (W : Checks F r) (δ f : Fin r → F) (j : Fin r) :
    (specialize W δ).transpose.mulVec f j = (paired W f j).eval (δ j) := by
  simp [Matrix.mulVec, dotProduct, paired, specialize, eval_finsetSum]

theorem paired_degree (W : Checks F r) (hd : ∀ i j, (W i j).natDegree ≤ d)
    (f : Fin r → F) (j : Fin r) : (paired W f j).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_mul_le.trans (by simpa using hd i j))

/-- A single nonsingular combination of the coefficient matrices suffices.
Only the implication for identically zero polynomials is needed. -/
def Separates (W : Checks F r) : Prop :=
  ∃ L : (Fin r → F) → (Fin r → F), Function.Injective L ∧
    ∀ f j, paired W f j = 0 → L f j = 0

variable [Fintype F]

open scoped Classical in
private theorem zero_columns (W : Checks F r) (hW : Separates W) (J : Finset (Fin r)) :
    #{f : Fin r → F | ∀ j ∈ J, paired W f j = 0} ≤ Fintype.card F ^ (r - J.card) := by
  obtain ⟨L, hL, hzero⟩ := hW
  let D := (univ : Finset (Fin r)) \ J
  let proj : (Fin r → F) → (↥D → F) := fun f j => L f j.val
  have hcard : (univ : Finset (↥D → F)).card = Fintype.card F ^ (r - J.card) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_sdiff_of_subset (subset_univ _)]
    simp
  rw [← hcard]
  apply card_le_card_of_injOn proj (fun _ _ => mem_univ _)
  intro f hf g hg e
  apply hL
  funext j
  by_cases hj : j ∈ J
  · rw [hzero _ _ ((mem_filter.mp hf).2 j hj), hzero _ _ ((mem_filter.mp hg).2 j hj)]
  · exact congrFun e ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩

open scoped Classical in
private theorem matrix_kernel_count (M : Matrix (Fin r) (Fin r) F) :
    #{v : Fin r → F | M.mulVec v = 0} =
      Fintype.card F ^ Module.finrank F (LinearMap.ker M.mulVecLin) := by
  rw [← Fintype.card_subtype]
  rw [← Module.card_eq_pow_finrank (K := F)]
  exact Fintype.card_congr (Equiv.refl _)

open scoped Classical in
theorem transpose_count (M : Matrix (Fin r) (Fin r) F) :
    #{v : Fin r → F | M.mulVec v = 0} = #{f : Fin r → F | M.transpose.mulVec f = 0} := by
  rw [matrix_kernel_count, matrix_kernel_count]
  have e := M.rank_transpose
  unfold Matrix.rank at e
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  have ht := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [e] at ht
  rw [Nat.add_left_cancel (h.trans ht.symm)]

open scoped Classical in
private theorem eval_count (q : F[X]) (hq : q.natDegree ≤ d) :
    #{x : F | q.eval x = 0} ≤ (if q = 0 then Fintype.card F else 0) + d := by
  by_cases e : q = 0
  · simp [e]
  rw [ite_eq_right e, zero_add]
  refine (card_le_card ?_).trans ((q.roots.toFinset_card_le).trans ((card_roots' q).trans hq))
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots e).mpr (mem_filter.mp hx).2)

open scoped Classical in
private theorem seed_count (W : Checks F r) (hd : ∀ i j, (W i j).natDegree ≤ d)
    (f : Fin r → F) :
    #{δ : Fin r → F | (specialize W δ).transpose.mulVec f = 0} ≤
      ∏ j, ((if paired W f j = 0 then Fintype.card F else 0) + d) := by
  let s : Fin r → Finset F := fun j => univ.filter (fun x => (paired W f j).eval x = 0)
  have hsub : (univ.filter fun δ : Fin r → F => (specialize W δ).transpose.mulVec f = 0) ⊆
      Fintype.piFinset s := by
    intro δ hδ
    apply Fintype.mem_piFinset.mpr
    intro j
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← specialize_transpose, (mem_filter.mp hδ).2]
    rfl
  apply (card_le_card hsub).trans
  rw [Fintype.card_piFinset]
  exact prod_le_prod (fun j _ => eval_count _ (paired_degree W hd f j))

open scoped Classical in
private theorem mask_count (W : Checks F r) (hW : Separates W) (J : Finset (Fin r)) :
    (∑ f : Fin r → F, ∏ j ∈ J, if paired W f j = 0 then Fintype.card F else 0)
      ≤ Fintype.card F ^ r := by
  simp only [prod_ite_zero, prod_const, ← sum_filter, sum_const, smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (zero_columns W hW J)).trans ?_
  rw [← pow_add, Nat.sub_add_cancel (by simpa using card_le_univ J)]

open scoped Classical in
/-- The exact product-space count. The binomial expansion over masks counts
each fiber before summation. No independence of the columns of W is assumed. -/
theorem powerCount (W : Checks F r) (hd : ∀ i j, (W i j).natDegree ≤ d) (hW : Separates W) :
    #{ω : Draw F r | (specialize W ω.1).mulVec ω.2 = 0}
      ≤ Fintype.card F ^ r * (d + 1)^r := by
  let w := fun (f : Fin r → F) (j : Fin r) =>
    if paired W f j = 0 then Fintype.card F else 0
  calc
    _ = ∑ δ : Fin r → F, #{ξ : Fin r → F | (specialize W δ).mulVec ξ = 0} := by
      simp only [card_filter, Fintype.sum_prod_type]
    _ = ∑ f : Fin r → F, #{δ : Fin r → F | (specialize W δ).transpose.mulVec f = 0} := by
      simp_rw [transpose_count (specialize W _)]
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ f : Fin r → F, ∏ j, (w f j + d) := sum_le_sum fun f _ => seed_count W hd f
    _ = ∑ J ∈ (univ : Finset (Fin r)).powerset,
        (∑ f : Fin r → F, ∏ j ∈ J, w f j) * ∏ _j ∈ univ \ J, d := by
      simp_rw [prod_add, sum_mul]
      rw [sum_comm]
    _ ≤ ∑ J ∈ (univ : Finset (Fin r)).powerset,
        Fintype.card F ^ r * ∏ _j ∈ univ \ J, d :=
      sum_le_sum fun J _ => Nat.mul_le_mul_right _ (mask_count W hW J)
    _ = _ := by
      rw [← mul_sum]
      have e := prod_add (fun _ : Fin r => (1 : ℕ)) (fun _ => d) univ
      simp only [prod_const_one, one_mul] at e
      rw [← e]
      simp [Nat.add_comm]

end RationalSwitch.Good
