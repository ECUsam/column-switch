import ExposureRate

/-! A counting comparison in the same label space on both sides. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureScale
open ProductAverage
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

theorem compare {X A Y : Type} [Fintype X] [Fintype A] [Fintype Y] [Nonempty A] [Nonempty Y]
    (P : X → A → Prop) (Q : Y → Prop) (c : ℕ)
    (small : c * Fintype.card Y ≤ 2 * Fintype.card X * Fintype.card A)
    (count : (univ.filter fun z : X × A => P z.1 z.2).card ≤ c * (univ.filter Q).card) :
    (∑ x, prob (P x)) ≤ 2 * ∑ _x : X, prob Q := by
  rw [ExposureRate.rectangle,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    prob,← mul_div_assoc]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  have h := Nat.mul_le_mul_right (Fintype.card Y) count
  rw [mul_right_comm c] at h
  have z := h.trans (Nat.mul_le_mul_right _ small)
  rw [mul_right_comm (2 * Fintype.card X)] at z
  exact_mod_cast z

theorem sizes {m b r q x : ℕ}
    (h : (q-1)^b ≤ x) (small : 2*((m+b)*r) < q) :
    q^(b*r) * (q^m)^r ≤ 2 * x^r * ((q-1)^m)^r := by
  have hr := (ExposureRate.factor small).le
  rw [add_mul,pow_add,pow_add,mul_comm (q ^ (m*r)),mul_comm ((q-1) ^ (m*r)),
    ← mul_assoc 2] at hr
  rw [← pow_mul,← pow_mul]
  refine hr.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  rw [pow_mul]
  exact Nat.pow_le_pow_left h _

end CST2.ExposureScale
#print axioms CST2.ExposureScale.compare
#print axioms CST2.ExposureScale.sizes
