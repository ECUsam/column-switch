import ClockBankWire
import Mathlib.Tactic.FieldSimp

/-! The seeds left over after shuffling belong only to the proof.
The experiment in the final statement has no auxiliary seed array. -/
noncomputable section
open Finset
namespace RationalSwitch.Clock

theorem erase {U W : Type} (D : Type) [Fintype U] [Fintype W]
    [Fintype D] [Nonempty D] (f : U × W → ℚ) :
    (∑ x : U × W × D, f (x.1,x.2.1)) / (Fintype.card (U × W × D) : ℚ) =
      (∑ x, f x) / (Fintype.card (U × W) : ℚ) := by
  have nz : (Fintype.card D : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, Fintype.card_prod, Nat.cast_mul]
  rw [← mul_assoc, mul_comm (↑(Fintype.card D) : ℚ), mul_div_mul_right _ _ nz]

end RationalSwitch.Clock

