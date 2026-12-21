import HybridArkNumbers
import HybridDKTScalar

/-! Numerical specialization of ArkLib's shifted-height finite-list theorem.
The external module HybridArkBridge supplies the finite-list theorem itself.
This file can be checked without any ArkLib dependency. -/
open Polynomial
open scoped Classical
noncomputable section
namespace CST2.HybridArkEstimate
open HybridArkNumbers HybridDKT
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

/-- This hypothesis states only the scalar interpolation result for a
positive slot surplus at one finite tuple. It has no commitment, projection,
domain size beyond the prescribed n, or support-recovery hypothesis. -/
def Sharp (F : Type) [Field F] : Prop :=
  ∀ (domain : Fin 65536 ↪ F) (received : Fin 65536 → F),
    firstOrderCurveShiftedRowSlotBound 16383 30920 96 43 181 65536 1 7000 <
      firstOrderCurveShiftedHeightSlotCount 16383 30920 96 43 181 1 7000 →
    (ringChar F = 0 ∨ max (16384 - 1) 181 < ringChar F) →
    ∀ (S : Finset F[X]), accepted domain received 16384 30920 S →
      (S.card : ℚ) ≤
        ((65536 * firstOrderListWeight 16384 181 43 : ℕ) : ℚ) /
          ((30920 - 16384 + 1 : ℕ) : ℚ)

theorem round_down (c : ℕ)
    (hc : (c : ℚ) ≤ ((65536 * firstOrderListWeight 16384 181 43 : ℕ) : ℚ) /
        ((30920 - 16384 + 1 : ℕ) : ℚ)) :
    c ≤ 162578044189 := by
  rw [weight] at hc
  have hb : ((65536 * 36062576727 : ℕ) : ℚ) / ((30920 - 16384 + 1 : ℕ) : ℚ) <
      ((162578044190 : ℕ) : ℚ) := by decide +kernel
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp (hc.trans_lt hb))

variable {F : Type} [Field F] {p : ℕ} [CharP F p]

theorem finite (h : Sharp F) (hp : p = 2013265921 ∨ p = 2130706433) :
    Scalar F 65536 16384 30920 162578044189 := by
  have hchar : max (16384-1) 181 < ringChar F := by
    rw [ringChar.eq F p]
    rcases hp with rfl | rfl <;> decide +kernel
  intro domain y S hS
  exact round_down _ (h domain y surplus (Or.inr hchar) S hS)

theorem for_hybrid (h : Sharp F) (hp : p = 2013265921 ∨ p = 2130706433) :
    Scalar F 65536 16384 30920 8999889007802 :=
  fun domain y S hS => (finite h hp domain y S hS).trans rounding.2.2

end CST2.HybridArkEstimate
#print axioms CST2.HybridArkEstimate.round_down
#print axioms CST2.HybridArkEstimate.finite
#print axioms CST2.HybridArkEstimate.for_hybrid
