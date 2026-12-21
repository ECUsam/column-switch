import TensorUniform
import TensorPlane
import SetupExposure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Appendix E.2. The equal-fiber statement is on the original
finite history class. The direction is independent of its translate. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureLocal

def Uniform {Ω V F : Type} [Fintype Ω] [Field F] [AddCommGroup V] [Module F V]
    (R : Setoid Ω) (z : Ω → V) (W : Submodule F V) : Prop :=
  ∀ x, ∃ m : ℕ, ∀ v, ((Filtration.fiber R x).filter (fun y => z y = v)).card =
    if v - z x ∈ W then m else 0

end CST2.ExposureLocal

namespace CST2.ExposureRule
variable {F : Type} [Field F]

def special (W : Submodule F (F × F)) : Prop :=
  (∀ z ∈ W, z.1 = 0) ∨ (∀ z ∈ W, z.2 = 0) ∨ (∀ z ∈ W, z.1 = z.2)

variable [DecidableEq F]

def scalar (W : Submodule F F) (x : F) : ℕ := if W = ⊤ ∧ x = 0 then 1 else 0

def pair (W : Submodule F (F × F)) (z : F × F) : ℕ :=
  if W = ⊥ then 0 else if W = ⊤ then TensorPlane.score z
  else if special W then TensorPlane.score z - (if z ∈ W then 1 else 0)
  else if 0 < TensorPlane.score z then 1 else 0

theorem special_mem {W : Submodule F (F × F)} (hs : special W)
    (z : F × F) (hz : z ∈ W) : 1 ≤ TensorPlane.score z := by
  have he : z.1 = 0 ∨ z.2 = 0 ∨ z.1 = z.2 :=
    hs.imp (fun h => h z hz) (fun h => h.imp (fun a => a z hz) (fun a => a z hz))
  unfold TensorPlane.score
  rw [ite_eq_left he]
  split <;> decide

end CST2.ExposureRule
#print axioms CST2.ExposureRule.special_mem
