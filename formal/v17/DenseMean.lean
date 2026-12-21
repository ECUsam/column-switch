import TripleUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order

/-! Restore the common denominator to display (16) as an inequality
about the arithmetic mean over the ordered draws. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DenseMean
open TripleBalance TripleLines TripleScore TripleUpper
set_option maxHeartbeats 1800000

def draws (L : ℕ) : ℚ := (L:ℚ)*((L:ℚ)-1)*((L:ℚ)-2)

theorem normalize {L n Z T D : ℕ} (hL : 3 ≤ L) :
    (upper L n Z T D : ℚ) / draws L =
    (D:ℚ) + (3*(Z:ℚ)-D)*((cap n T Z-2:ℕ):ℚ)/((L:ℚ)-2) := by
  have h : (3:ℚ) ≤ L := by exact_mod_cast hL
  have h₀ : 0 < (L:ℚ) := by linarith
  have h₁ : 0 < (L:ℚ)-1 := by linarith
  have h₂ : 0 < (L:ℚ)-2 := by linarith
  unfold draws upper budget
  push_cast
  field_simp

variable {X J A : Type} [Fintype X] [Fintype J] {Z T D a w : ℕ}

theorem equation16 (word : X → J → A) (hit : X → Finset J) (line : X → X → Finset X)
    (hp : ∀ x y, x ≠ y → (equal word x y).card ≤ Z)
    (hT : Z < T) (hD : D ≤ 3*Z) (hh : ∀ x, T ≤ (hit x).card) (hc : consistent hit word)
    (he : ∀ x y, x ∈ line x y ∧ y ∈ line x y)
    (hl : ∀ x y, x ≠ y → ∀ u ∈ line x y, ∀ v ∈ line x y, u ≠ v →
      ∀ j, word u j = word v j → word x j = word y j)
    (ho : ∀ x y, x ≠ y → ∀ z, z ∉ line x y → total word x y z ≤ D)
    (hL : 3 ≤ Fintype.card X) (ha : a < Fintype.card X)
    (hw : Fintype.card X * T = a * Fintype.card J + w) :
    let L := Fintype.card X
    let n := Fintype.card J
    let mean := (ordered (total word):ℚ)/draws L
    (lower L n a w:ℚ)/draws L ≤ mean ∧
      mean ≤ (D:ℚ) + (3*(Z:ℚ)-D)*((cap n T Z-2:ℕ):ℚ)/((L:ℚ)-2) := by
  intro L n mean
  have h : (3:ℚ) ≤ L := by exact_mod_cast hL
  have hn : 0 ≤ draws L :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [← normalize hL]
  exact ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr (lower_bound hit word hh hc hL ha hw)) hn,
    div_le_div_of_nonneg_right (Int.cast_le.mpr (upper_bound word hit line hp hT hD hh hc he hl ho)) hn⟩

end CST2.DenseMean
#print axioms CST2.DenseMean.normalize
#print axioms CST2.DenseMean.equation16
