import ExposureOrder
import ExposureRule

/-! E.2. Scalar failure selects an exposure mask. When all outputs
within each row vanish together, an arbitrary fixed mask suffices. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureScalar
open Tensor TensorMask ExposureOrder
set_option maxHeartbeats 2800000

variable {F J : Type} [Field F] [DecidableEq F] [Fintype J] {n Z : ℕ}

def zeros (z : J × Word Bool n → F) : ℕ := ∑ a, if z a = 0 then 1 else 0

theorem point (W : Submodule F F) (x : F) :
    ExposureRule.scalar W x = finrank F W * (if x = 0 then 1 else 0) := by
  by_cases h : W = ⊤
  · subst W
    simp [ExposureRule.scalar,finrank_top,finrank_self]
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top,finrank_self] at lt
  simp [ExposureRule.scalar,h,show finrank F W = 0 by omega]

variable (U : Word Bool n → Submodule F F) (z : J × Word Bool n → F)

theorem scalar (bad : Z < zeros z) :
    ∃ s, target 1 n Z (∑ i, finrank F (U i)) ≤ cost U ExposureRule.scalar z s := by
  apply witness U ExposureRule.scalar z (by decide)
  intro W
  simp only [point,← mul_sum,one_mul]
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ bad

theorem any_order (same : ∀ j a b, z (j,a) = 0 ↔ z (j,b) = 0) (s u : Word Bool n) :
    cost U ExposureRule.scalar z s = cost U ExposureRule.scalar z u := by
  have collapse (v : Word Bool n) :
      cost U ExposureRule.scalar z v =
        ∑ j, (∑ i, finrank F (U i)) * (if z (j,s) = 0 then 1 else 0) := by
    rw [cost,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [← sum_order U v,sum_mul]
    exact sum_congr rfl fun a _ => by simp only [point,same j a s]
  rw [collapse s,collapse u]

theorem one (bad : Z < zeros z)
    (same : ∀ j a b, z (j,a) = 0 ↔ z (j,b) = 0) (s : Word Bool n) :
    target 1 n Z (∑ i, finrank F (U i)) ≤ cost U ExposureRule.scalar z s := by
  obtain ⟨u,hu⟩ := scalar U z bad
  rwa [any_order U z same s u]

end CST2.ExposureScalar
#print axioms CST2.ExposureScalar.point
#print axioms CST2.ExposureScalar.scalar
#print axioms CST2.ExposureScalar.any_order
#print axioms CST2.ExposureScalar.one
