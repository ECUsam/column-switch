import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-! Column Switch, Section 5.1. Algebra of the honest batch update.
All sums over samples are indexed by draw number, not distinct indices.
The authentication and the transcript are outside these statements. -/
namespace CST2.HonestBatch
variable {E I J R B : Type} [Field E] [Fintype I] [Fintype R] [Fintype B]

def dot (x y : I → E) : E := ∑ i, x i * y i

/-- Contracting any number of rows before or after encoding agrees. -/
theorem contract_encode (D : J → I → E) (X : B → I → E) (w : B → E) (j : J) :
    dot (D j) (fun i => ∑ b, w b * X b i) =
      ∑ b, w b * dot (D j) (X b) := by
  simp only [dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Each sampled position contributes once per occurrence. -/
theorem update (D : J → I → E) (idx : R → J) (η : R → E)
    (x w : I → E) (ν : E) (v : R → E)
    (state : dot w x = ν) (honest : ∀ r, dot (D (idx r)) x = v r) :
    dot (fun i => w i + ∑ r, η r * D (idx r) i) x = ν + dot η v := by
  rw [← state]
  unfold dot
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← honest r]
  simp only [dot, Finset.mul_sum, mul_assoc]

end CST2.HonestBatch

#print axioms CST2.HonestBatch.contract_encode
#print axioms CST2.HonestBatch.update
