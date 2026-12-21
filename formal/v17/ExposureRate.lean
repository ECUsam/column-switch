import ExposureTag
import ProductAverage
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact comparison of the two sample-space sizes. Excluding
zero diagonals costs less than two in the entire joint experiment,
not a separate factor of two per block. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureRate
set_option maxHeartbeats 1700000

theorem bernoulli (q n : ℕ) :
    q^n * q ≤ (q-1)^n * q + n*q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := Nat.mul_le_mul_right q ih
    have h₂ := Nat.mul_le_mul_right q
      (Nat.pow_le_pow_left (Nat.sub_le q 1) n)
    cases q with
    | zero => simp
    | succ q =>
      rw [Nat.succ_sub_one] at h₁ h₂ ⊢
      rw [pow_succ,pow_succ]
      linarith only [h₁,h₂]

theorem factor {q n : ℕ} (h : 2*n < q) : q^n < 2*(q-1)^n := by
  have hp : 0 < q := (Nat.zero_le _).trans_lt h
  have lt := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hp (n:=n))
  by_contra! bad
  have hi := Nat.mul_le_mul_right q bad
  linarith only [bernoulli q n,lt,hi]

theorem sample_size {I J F : Type} [Fintype I] [Fintype J] [Field F] [Fintype F]
    (h : 2 * (Fintype.card J * Fintype.card I) < Fintype.card F) :
    Fintype.card (I → J → F) < 2 * Fintype.card (I → J → Fˣ) := by
  simp only [Fintype.card_fun,Fintype.card_units,← pow_mul]
  exact factor h

variable {X A Y : Type} [Fintype X] [Fintype A] [Fintype Y]

theorem rectangle (P : X → A → Prop) :
    (∑ x, ProductAverage.prob (P x)) =
      ((univ.filter fun z : X × A => P z.1 z.2).card : ℚ) / Fintype.card A := by
  unfold ProductAverage.prob
  rw [← sum_div,card_filter,Fintype.sum_prod_type]
  simp only [Nat.cast_sum,card_filter]

theorem compare [Nonempty A] [Nonempty Y] (P : X → A → Prop) (Q : Y → Prop)
    (c : ℕ) (small : Fintype.card Y < 2 * Fintype.card A)
    (count : (univ.filter fun z : X × A => P z.1 z.2).card ≤ c * (univ.filter Q).card) :
    (∑ x, ProductAverage.prob (P x)) ≤ 2 * c * ProductAverage.prob Q := by
  rw [rectangle,ProductAverage.prob,← mul_div_assoc]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  have hc := Nat.mul_le_mul count small.le
  rw [show c * (univ.filter Q).card * (2 * Fintype.card A) =
    2 * c * (univ.filter Q).card * Fintype.card A by ring] at hc
  exact_mod_cast hc

end CST2.ExposureRate
#print axioms CST2.ExposureRate.bernoulli
#print axioms CST2.ExposureRate.factor
#print axioms CST2.ExposureRate.sample_size
#print axioms CST2.ExposureRate.rectangle
#print axioms CST2.ExposureRate.compare
