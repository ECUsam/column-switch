import TensorImage
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! The m independent seed rows of a dense tensor code. For a message
pair, a single row acts with the very same coefficients in both components. -/
open Finset
noncomputable section
namespace CST2.ExposureSeed
open Tensor
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {b m n : ℕ}

def dot (x : Fin b → V) : (Fin b → F) →ₗ[F] V where
  toFun u := ∑ i, u i • x i
  map_add' u v := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a u := by simp only [Pi.smul_apply,smul_sum,smul_eq_mul,smul_smul,RingHom.id_apply]

theorem atBasis (x : Fin b → V) (i : Fin b) :
    dot (F:=F) x (Pi.single i 1) = x i := by
  change (∑ j, (Pi.single i (1:F) : Fin b → F) j • x j) = _
  simp [Pi.single_apply,ite_smul]

abbrev Seed (F : Type) (b m n : ℕ) := Fin m → Word Bool n → Fin b → F
abbrev Message (V : Type) (b n : ℕ) := Word Bool n → Fin b → V

def encode (x : Message V b n) (w : Seed F b m n) (a : Fin m × Word Bool n) : V :=
  TensorImage.encode (fun i => dot (x i) (w a.1 i)) a.2

def space (x : Message V b n) (i : Word Bool n) : Submodule F V :=
  LinearMap.range (dot (x i))

end CST2.ExposureSeed
#print axioms CST2.ExposureSeed.atBasis
