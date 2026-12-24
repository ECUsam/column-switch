import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The finite joint table law. Each address has its own nonempty finite answer space.
The coins of a strategy may occupy an extra address. Values are counted with
multiplicity, so an address can store a seed for a nonuniform answer sampler.
No independence of bad events, random query counts or stopping times is needed.
-/
open Finset
noncomputable section
namespace RationalSwitch.Joint

variable {I : Type} [DecidableEq I] {A : I → Type}

private def switch (i : I) : Equiv.Perm ((∀ j, A j) × A i) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

variable [Fintype I] [∀ i, Fintype (A i)]

/-- Swapping a table entry with an auxiliary draw preserves counting measure. -/
theorem resample (i : I) (f : (∀ i, A i) → ℚ) :
    (∑ w : (∀ i, A i), ∑ a : A i, f (Function.update w i a)) =
      (Fintype.card (A i) : ℚ) * ∑ w, f w := by
  have h := Equiv.sum_comp (switch (A := A) i) (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  exact h

variable [∀ i, Nonempty (A i)]

/-- Integrate a coordinatewise conditional estimate over the actual joint law.
Both charges may depend on the complete run, including the answer just opened. -/
theorem exchange (loss fee : (∀ i, A i) → I → ℚ)
    (fresh : ∀ (w : ∀ i, A i) (i : I),
      (∑ a : A i, loss (Function.update w i a) i) ≤
        ∑ a : A i, fee (Function.update w i a) i) :
    (∑ w : (∀ i, A i), ∑ i : I, loss w i) ≤ ∑ w : (∀ i, A i), ∑ i : I, fee w i := by
  rw [sum_comm, sum_comm (f := fun w i => fee w i)]
  refine sum_le_sum fun i _ => ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := A i)) : (0 : ℚ) < _)
  rw [← resample i (fun w => loss w i), ← resample i (fun w => fee w i)]
  exact sum_le_sum fun w _ => fresh w i

/-- A fee determined before opening its address can be charged once. The
hypothesis is a bound on an entire answer fibre, not on a chosen transcript. -/
theorem firstRead (loss fee : (∀ i, A i) → I → ℚ)
    (fresh : ∀ (w : ∀ i, A i) (i : I),
      (∑ a : A i, loss (Function.update w i a) i) ≤
        (Fintype.card (A i) : ℚ) * fee w i) :
    (∑ w : (∀ i, A i), ∑ i : I, loss w i) ≤ ∑ w : (∀ i, A i), ∑ i : I, fee w i := by
  rw [sum_comm, sum_comm (f := fun w i => fee w i)]
  refine sum_le_sum fun i _ => ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := A i)) : (0 : ℚ) < _)
  rw [← resample i (fun w => loss w i), mul_sum]
  exact sum_le_sum fun w _ => fresh w i

end RationalSwitch.Joint
