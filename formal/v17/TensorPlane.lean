import TensorCost
import Mathlib.Data.Fintype.BigOperators

/-! Plane charges on conditional uniform pairs. The three singular
lines overlap at the origin, whose score is two. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TensorPlane
open Filtration TensorMoment
set_option maxHeartbeats 2200000

variable {F : Type} [DecidableEq F] [Zero F]

def score (z : F × F) : ℕ :=
  if z = (0,0) then 2 else if z.1 = 0 ∨ z.2 = 0 ∨ z.1 = z.2 then 1 else 0

theorem cap (z : F × F) : score z ≤ 2 := by
  unfold score
  split_ifs <;> decide

theorem top (z : F × F) : score z = 2 ↔ z = (0,0) := by
  unfold score
  split_ifs <;> simp_all

theorem lines (x y : F) : (score (x,y) : ℚ) =
    (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) +
    (if x = y then 1 else 0) - (if (x,y) = (0,0) then 1 else 0) := by
  by_cases h : x = 0
  · subst x
    by_cases h' : y = 0
    · subst y
      norm_num [score]
    · simp [score,h',Ne.symm h']
  by_cases h' : y = 0
  · subst y
    simp [score,h]
  by_cases e : x = y <;> simp [score,h,h',e]

variable [Fintype F]

theorem score_sum : (∑ z : F × F, (score z : ℚ)) = 3 * (Fintype.card F : ℚ) - 1 := by
  rw [Fintype.sum_prod_type]
  simp only [lines,sum_sub_distrib,sum_add_distrib]
  have correction : (∑ x : F, ∑ y : F, if (x,y) = (0,0) then (1:ℚ) else 0) = 1 := by
    rw [← Fintype.sum_prod_type (fun z : F × F => if z = (0,0) then (1:ℚ) else 0)]
    simp
  rw [correction]
  simp
  ring

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℚ} {R : Setoid Ω} {z : Ω → F × F}

theorem uniform (hμ : ∀ x, 0 ≤ μ x)
    (pairs : ∀ x v, ∑ y ∈ (fiber R x).filter (fun y => z y = v), μ y =
      (∑ y ∈ fiber R x, μ y) * (1/(Fintype.card F : ℚ)^2)) :
    Local μ (3/(Fintype.card F : ℚ)) R (fun y => score (z y)) 2 := by
  have hp : (0 : ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  apply TensorCost.plane hμ hp (fun _ => cap _)
  · intro x
    rw [← Finset.sum_fiberwise (fiber R x) z]
    calc
      _ = ∑ v : F × F, ((∑ y ∈ fiber R x, μ y) * (1/(Fintype.card F : ℚ)^2)) *
          (score v : ℚ) := by
        refine sum_congr rfl fun v _ => ?_
        rw [← pairs x v,sum_mul]
        refine sum_congr rfl fun y hy => ?_
        rw [(mem_filter.mp hy).2]
      _ ≤ _ := by rw [← mul_sum,score_sum]; exact le_of_eq (by ring)
  · intro x
    simp only [top]
    exact (pairs x (0,0)).le

end CST2.TensorPlane
#print axioms CST2.TensorPlane.cap
#print axioms CST2.TensorPlane.top
#print axioms CST2.TensorPlane.lines
#print axioms CST2.TensorPlane.score_sum
#print axioms CST2.TensorPlane.uniform
