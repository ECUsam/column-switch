import GoodRS
import Mathlib.FieldTheory.RatFunc.Basic

/-! Uniqueness of the fraction on a fixed support and of the polynomial
quotient used for extraction after monic normalization. -/
open Polynomial
noncomputable section
namespace RationalSwitch.Good

variable {F : Type} [Field F] {n b l : ℕ} {x V : Fin n → F}
  {S : Finset (Fin n)} {D E P Q : F[X]}

/-- Uniqueness as an identity in the rational function field. The values of
the denominators at individual support points need not be invertible. -/
theorem fraction_unique (hx : Function.Injective x) (hs : b + l ≤ S.card)
    (hd : D ≠ 0) (he : E ≠ 0) (hd' : D.natDegree ≤ l) (he' : E.natDegree ≤ l)
    (hp : P.natDegree < b) (hq : Q.natDegree < b)
    (hf : Fits x S V D P) (hg : Fits x S V E Q) :
    algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) D =
      algebraMap F[X] (RatFunc F) Q / algebraMap F[X] (RatFunc F) E := by
  have h := cross_identity hx hf hg (by omega)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hd) (RatFunc.algebraMap_ne_zero he),
    ← map_mul, ← map_mul, mul_comm P E, mul_comm Q D, h]

private theorem quotient_scale (P : F[X]) (hd : D.Monic) (he : E.Monic) :
    (E * P) /ₘ (E * D) = P /ₘ D := by
  apply (div_modByMonic_unique _ (E * (P %ₘ D)) (he.mul hd) ?_).1
  constructor
  · rw [mul_assoc, ← mul_add, modByMonic_add_div]
  rw [degree_mul, degree_mul]
  exact WithBot.add_lt_add_left (degree_ne_bot.mpr he.ne_zero) (degree_modByMonic_lt P hd)

/-- The extraction quotient is the same for any two valid monic denominators,
including unreduced choices. -/
theorem quotient_unique (hx : Function.Injective x) (hs : b + l ≤ S.card)
    (hd : D.Monic) (he : E.Monic) (hd' : D.natDegree ≤ l) (he' : E.natDegree ≤ l)
    (hp : P.natDegree < b) (hq : Q.natDegree < b)
    (hf : Fits x S V D P) (hg : Fits x S V E Q) : P /ₘ D = Q /ₘ E := by
  have h := cross_identity hx hf hg (by omega)
  rw [← quotient_scale P hd he, ← quotient_scale Q he hd, h, mul_comm D E]

end RationalSwitch.Good
