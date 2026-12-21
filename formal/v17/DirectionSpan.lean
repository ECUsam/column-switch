import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Elementary interpolation on a finite set of distinct affine points.
Multiplication by a coordinate shifts the exponent by one. Keeping all
such shifts in the subspace lets us multiply by linear separators. -/
open Finset
namespace CST2.DirectionSpan

variable {K : Type} [Field K] {k : ℕ}

def mon (S : Finset (Fin k → K)) (a : Fin k → ℕ) : (↥S → K) :=
  fun x => ∏ i, x.val i ^ a i

theorem step (S : Finset (Fin k → K)) (a : Fin k → ℕ) (i : Fin k) (y : ↥S) :
    mon S (fun t => a t + if t = i then 1 else 0) y = mon S a y * y.val i := by
  unfold mon
  simp_rw [pow_add, prod_mul_distrib]
  simp

theorem separate (S : Finset (Fin k → K)) (W : Submodule K (↥S → K))
    (h : ∀ a, mon S a ∈ W) (x : ↥S) (T : Finset ↥S) :
    ∃ f : ↥S → K, f x = 1 ∧ (∀ y ∈ T, y ≠ x → f y = 0) ∧
      ∀ a, (fun y => mon S a y * f y) ∈ W := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, rfl, by simp, fun a => ?_⟩
    simpa using h a
  | @insert b T _ ih =>
    obtain ⟨f,hx,hT,hf⟩ := ih
    by_cases hb : b = x
    · refine ⟨f,hx,?_,hf⟩
      intro y hy hne
      exact hT y ((mem_insert.mp hy).resolve_left (fun he => hne (he.trans hb))) hne
    have hi : ∃ i, x.val i ≠ b.val i := by
      by_contra! he
      exact hb (Subtype.ext (funext he).symm)
    obtain ⟨i,hi⟩ := hi
    let c := (x.val i - b.val i)⁻¹
    let g := fun y : ↥S => (y.val i - b.val i) * c * f y
    refine ⟨g, ?_, ?_, ?_⟩
    · simp [g, c, hx, mul_inv_cancel₀ (sub_ne_zero.mpr hi)]
    · intro y hy hne
      rcases mem_insert.mp hy with rfl | hy
      · simp [g]
      · simp [g, hT y hy hne]
    · intro a
      let a' : Fin k → ℕ := fun t => a t + if t = i then 1 else 0
      have hm := W.smul_mem c (W.sub_mem (hf a') (W.smul_mem (b.val i) (hf a)))
      convert hm using 1
      funext y
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, a', step, g]
      ring

/-- On a finite set of points over any field, monomial evaluations span
all functions, including the empty and singleton cases. -/
theorem span (S : Finset (Fin k → K)) (W : Submodule K (↥S → K))
    (h : ∀ a, mon S a ∈ W) : W = ⊤ := by
  classical
  have single (x : ↥S) : (fun y : ↥S => if y = x then (1 : K) else 0) ∈ W := by
    obtain ⟨f,hx,hT,hf⟩ := separate S W h x univ
    have he : f = (fun y => if y = x then 1 else 0) := by
      funext y
      by_cases hy : y = x
      · simp [hy, hx]
      · simp [hy, hT y (mem_univ _) hy]
    rw [← he]
    simpa [mon] using hf (fun _ => 0)
  apply top_unique
  intro g _
  have hm := W.sum_mem (t := univ) (fun x _ => W.smul_mem (g x) (single x))
  have he : (∑ x : ↥S, g x • (fun y : ↥S => if y = x then (1 : K) else 0)) = g := by
    funext y
    simp [smul_eq_mul]
  rw [he] at hm
  exact hm

end CST2.DirectionSpan
#print axioms CST2.DirectionSpan.step
#print axioms CST2.DirectionSpan.separate
#print axioms CST2.DirectionSpan.span
