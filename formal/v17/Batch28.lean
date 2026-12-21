import ProductAverage
import Mathlib.Algebra.Polynomial.Roots

/-! Appendix A.2. Freeze the direction tape and the old-query sample.
The 27 shared coordinates have shifts z_j and powers 2 through 28.
The next occurrence has power 1. I indexes any further occurrences,
including repeated queries. No distinctness of sampled leaves is needed. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.Batch28
open ProductAverage

variable {E I : Type} [Field E] [Fintype I]

def error (e : E) (z v : Fin 27 → E) (a : E) (u : I → E) (x : E × (I → E)) :=
  e + (∑ j, v j * (z j + x.1 ^ (j.val+2))) + a*x.1 + ∑ i, u i * x.2 i

variable [Fintype E]

/-- The shifted constant can vanish even for nonzero old error. The
higher coefficients recover every shared residual independently. -/
theorem powers (e : E) (z v : Fin 27 → E) (a : E) (h : e ≠ 0 ∨ v ≠ 0 ∨ a ≠ 0) :
    (univ.filter fun t : E => e + (∑ j, v j * (z j + t ^ (j.val+2))) + a*t = 0).card ≤ 28 := by
  let p : E[X] := C (e + ∑ j, v j * z j) +
    (∑ j, C (v j) * X ^ (j.val+2)) + C a * X ^ 1
  have cv (i : Fin 27) : p.coeff (i.val+2) = v i := by
    simp only [p, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C]
    simp [Fin.ext_iff.symm]
  have ca : p.coeff 1 = a := by
    simp only [p, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C]
    simp
  have ce : p.coeff 0 = e + ∑ j, v j * z j := by
    simp only [p, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C]
    simp
  have hp : p ≠ 0 := by
    intro hz
    have hv : v = 0 := by
      funext i
      rw [← cv, hz, coeff_zero]
      rfl
    have ha : a = 0 := by rw [← ca, hz, coeff_zero]
    have he : e = 0 := by simpa [hv,hz] using ce.symm
    exact h.elim (· he) (fun hh => hh.elim (· hv) (· ha))
  have hd : p.natDegree ≤ 28 := by
    apply (natDegree_add_le ..).trans
    refine max_le ((natDegree_add_le ..).trans (max_le ?_ ?_))
      ((natDegree_C_mul_X_pow_le ..).trans (by decide))
    · rw [natDegree_C]
      exact Nat.zero_le _
    · apply natDegree_sum_le_of_forall_le
      intro j _
      exact (natDegree_C_mul_X_pow_le ..).trans (by omega)
  refine le_trans (card_le_card ?_)
    ((Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hd))
  intro t ht
  have he := (mem_filter.mp ht).2
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  simpa only [p, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
    pow_one, mul_add, sum_add_distrib, add_assoc] using he

/-- Translating a zero by a coordinate with nonzero coefficient gives
an injection of E times the zero set into the full random tape. -/
theorem independent (b : E) (u : I → E) (hu : u ≠ 0) :
    prob (fun y : I → E => b + ∑ i, u i * y i = 0) ≤ 1 / (Fintype.card E : ℚ) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  change u j ≠ 0 at hj
  let A := univ.filter fun y : I → E => b + ∑ i, u i * y i = 0
  let f : E × ↥A → (I → E) := fun w i => w.2.val i + if i = j then w.1 else 0
  have H (w : E × ↥A) : b + ∑ i, u i * f w i = u j * w.1 := by
    have hw : b + ∑ i, u i * w.2.val i = 0 := (mem_filter.mp w.2.property).2
    simp only [f, mul_add, sum_add_distrib, ← add_assoc, hw, zero_add]
    simp
  have hf : Function.Injective f := by
    rintro ⟨x,s⟩ ⟨y,t⟩ he
    have hxy : x = y := mul_left_cancel₀ hj (by rw [← H (x,s), he, H])
    subst y
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i
    exact add_right_cancel (congrFun he i)
  have hc : Fintype.card E * A.card ≤ Fintype.card (I → E) := by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hf
  change (A.card:ℚ) / Fintype.card (I → E) ≤ _
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast hc

theorem bound (e : E) (z v : Fin 27 → E) (a : E) (u : I → E)
    (h : e ≠ 0 ∨ v ≠ 0 ∨ a ≠ 0 ∨ u ≠ 0) :
    prob (fun x => error e z v a u x = 0) ≤ 28 / (Fintype.card E : ℚ) := by
  by_cases hu : u = 0
  · subst u
    have h' : e ≠ 0 ∨ v ≠ 0 ∨ a ≠ 0 := by simpa using h
    apply pointwise (Equiv.prodComm E (I → E))
    intro y
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, error, Prod.swap,
      Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    exact_mod_cast powers e z v a h'
  · apply pointwise (Equiv.refl (E × (I → E)))
    intro t
    apply le_trans (independent (e + (∑ j, v j * (z j + t ^ (j.val+2))) + a*t) u hu)
    exact div_le_div_of_nonneg_right (by decide +kernel) (Nat.cast_nonneg _)

/-- Average over the old-query sample. Residuals and old errors may be
arbitrary functions of that sample, with all-zero instances excluded. -/
theorem sampled {Ω : Type} [Fintype Ω] [Nonempty Ω] (e : Ω → E) (z v : Ω → Fin 27 → E)
    (a : Ω → E) (u : Ω → I → E) :
    prob (fun x : Ω × E × (I → E) =>
      (e x.1 ≠ 0 ∨ v x.1 ≠ 0 ∨ a x.1 ≠ 0 ∨ u x.1 ≠ 0) ∧
      error (e x.1) (z x.1) (v x.1) (a x.1) (u x.1) x.2 = 0) ≤
      28 / (Fintype.card E : ℚ) := by
  apply pointwise (Equiv.refl (Ω × E × (I → E)))
  intro t
  by_cases h : e t ≠ 0 ∨ v t ≠ 0 ∨ a t ≠ 0 ∨ u t ≠ 0
  · simpa only [Equiv.refl_symm, Equiv.refl_apply, h, true_and] using
      bound (e t) (z t) (v t) (a t) (u t) h
  · simp only [Equiv.refl_symm, Equiv.refl_apply, h, false_and, prob,
      filter_false, card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (by decide +kernel) (Nat.cast_nonneg _)

end CST2.Batch28
#print axioms CST2.Batch28.powers
#print axioms CST2.Batch28.independent
#print axioms CST2.Batch28.bound
#print axioms CST2.Batch28.sampled
