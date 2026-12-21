import DirectionSpan
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators

/-! Weighted monomial reduction on the finite solution set. Each pure
power is replaceable by lower-weight monomials. Multiplying a relation
by a monomial translates every weight by the same amount, so strong
induction reduces all evaluations to a finite exponent box. -/
open Finset Module
namespace CST2.DirectionBox
open DirectionSpan
variable {K : Type} [Field K] {k : ℕ}

def wt (w a : Fin k → ℕ) := ∑ i, a i * w i

theorem wt_add (w a b : Fin k → ℕ) : wt w (a + b) = wt w a + wt w b := by
  simp only [wt, Pi.add_apply, add_mul, sum_add_distrib]

theorem wt_single (w : Fin k → ℕ) (i : Fin k) (n : ℕ) :
    wt w (Pi.single i n) = n * w i := by
  unfold wt
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, zero_mul]
  · simp

theorem mon_add (S : Finset (Fin k → K)) (a b : Fin k → ℕ) :
    mon S (a+b) = mon S a * mon S b := by
  funext x
  simp only [mon, Pi.add_apply, Pi.mul_apply, pow_add, prod_mul_distrib]

theorem translate (S : Finset (Fin k → K)) (W : Submodule K (↥S → K))
    (w b : Fin k → ℕ) (t : ℕ)
    (ih : ∀ a, wt w a < wt w b + t → mon S a ∈ W)
    (v : ↥S → K) (hv : v ∈ Submodule.span K {u | ∃ a, wt w a < t ∧ u = mon S a}) :
    mon S b * v ∈ W := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨a,ha,rfl⟩ := h
    rw [← mon_add]
    apply ih
    rw [wt_add]
    exact Nat.add_lt_add_left ha _
  | zero => rw [mul_zero]; exact W.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact W.smul_mem c hx

theorem reduce (S : Finset (Fin k → K)) (w d : Fin k → ℕ)
    (hr : ∀ i, mon S (Pi.single i (d i)) ∈
      Submodule.span K {v | ∃ a, wt w a < d i * w i ∧ v = mon S a})
    (a : Fin k → ℕ) :
    mon S a ∈ Submodule.span K
      (Set.range (fun b : ∀ i, Fin (d i) => mon S (fun i => (b i).val))) := by
  induction a using WellFounded.induction (measure (wt w)).wf with
  | h a ih =>
    by_cases hs : ∀ i, a i < d i
    · exact Submodule.subset_span ⟨fun i => ⟨a i,hs i⟩,rfl⟩
    obtain ⟨i,hi⟩ := not_forall.mp hs
    let b := fun j => a j - (Pi.single i (d i) : Fin k → ℕ) j
    have he : b + Pi.single i (d i) = a := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Pi.add_apply, b, Pi.single_eq_same]
        exact Nat.sub_add_cancel (le_of_not_gt hi)
      · simp [b, Pi.single_eq_of_ne hj]
    rw [← he, mon_add]
    apply translate S _ w b (d i * w i) _ _ (hr i)
    intro u hu
    apply ih
    change wt w u < wt w a
    rw [← he, wt_add, wt_single]
    exact hu

theorem bound (S : Finset (Fin k → K)) (w d : Fin k → ℕ) (_hd : ∀ i, 0 < d i)
    (hr : ∀ i, mon S (Pi.single i (d i)) ∈
      Submodule.span K {v | ∃ a, wt w a < d i * w i ∧ v = mon S a}) :
    S.card ≤ ∏ i, d i := by
  let f := fun b : ∀ i, Fin (d i) => mon S (fun i => (b i).val)
  have he : Submodule.span K (Set.range f) = ⊤ :=
    DirectionSpan.span S _ (reduce S w d hr)
  have h : finrank K (Submodule.span K (Set.range f)) ≤
      Fintype.card (∀ i, Fin (d i)) := finrank_range_le_card f
  rw [he,finrank_top,finrank_pi,Fintype.card_coe,Fintype.card_pi] at h
  simpa only [Fintype.card_fin] using h

end CST2.DirectionBox
#print axioms CST2.DirectionBox.wt_add
#print axioms CST2.DirectionBox.wt_single
#print axioms CST2.DirectionBox.mon_add
#print axioms CST2.DirectionBox.translate
#print axioms CST2.DirectionBox.reduce
#print axioms CST2.DirectionBox.bound
