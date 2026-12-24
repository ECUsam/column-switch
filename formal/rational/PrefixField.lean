import PrefixPrime
import PrefixDegree
import HeadRatio
import Mathlib.FieldTheory.Finite.GaloisField

/-! Arithmetic of the two frozen field towers and the ζ alphabet. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Prefix

def modulus (k : Bool) : ℕ := if k then 2130706433 else 2013265921

theorem modulus_eq (k : Bool) : (modulus k : ℚ) = Numeric.prime k := by
  cases k <;> decide +kernel

theorem modulus_prime (k : Bool) : Nat.Prime (modulus k) := by
  cases k
  · exact baby_prime
  · exact koala_prime

theorem tower_size {F K : Type} [Fintype F] [Fintype K] {k : Bool}
    (card : Fintype.card F = Compose.Head.q k)
    (tower : Fintype.card K = Fintype.card F ^ 3) :
    Fintype.card K = modulus k ^ 6 := by
  rw [tower, card, show Compose.Head.q k = modulus k ^ 2 from rfl, ← pow_mul]

theorem degree_size {F K : Type} [Fintype F] [Field K] [Fintype K] {k : Bool}
    (card : Fintype.card F = Compose.Head.q k)
    (tower : Fintype.card K = Fintype.card F ^ 3) :
    (Fintype.card (DegreeSix (modulus k) K) : ℚ) =
      (Numeric.prime k)^6 - (Numeric.prime k)^3 - (Numeric.prime k)^2 + Numeric.prime k := by
  let _ : Fact (modulus k).Prime := ⟨modulus_prime k⟩
  rw [degree_card _ _ (tower_size card tower), modulus_eq]

namespace Tower
variable (k : Bool)

scoped instance : Fact (modulus k).Prime := ⟨modulus_prime k⟩

abbrev Base := GaloisField (modulus k) 2
abbrev Extension := GaloisField (modulus k) 6

scoped instance : Fintype (Base k) := Fintype.ofFinite _
scoped instance : Fintype (Extension k) := Fintype.ofFinite _

def inclusion : Base k →ₐ[ZMod (modulus k)] Extension k :=
  Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd (by
    rw [GaloisField.finrank _ (by decide : 2 ≠ 0), GaloisField.finrank _ (by decide : 6 ≠ 0)]
    decide))

scoped instance : Algebra (Base k) (Extension k) := (inclusion k).toRingHom.toAlgebra

theorem base_size : Fintype.card (Base k) = Compose.Head.q k := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card (modulus k) 2 (by decide)

theorem extension_size : Fintype.card (Extension k) = Fintype.card (Base k) ^ 3 := by
  rw [base_size, ← Nat.card_eq_fintype_card, show Compose.Head.q k = modulus k ^ 2 from rfl,
    ← pow_mul]
  exact GaloisField.card (modulus k) 6 (by decide)

theorem alphabet_size :
    (Fintype.card (DegreeSix (modulus k) (Extension k)) : ℚ) =
      (Numeric.prime k)^6 - (Numeric.prime k)^3 - (Numeric.prime k)^2 + Numeric.prime k :=
  degree_size (base_size k) (extension_size k)

end Tower
end RationalSwitch.Prefix
