import Tensor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Balanced exposure for the tensor product. The first child corresponds
to false and has sum direction. The second uses the intersection. -/
noncomputable section
namespace CST2.TensorMask
open Tensor

def mask : {n : ℕ} → Word Bool n → Word Bool n → Word Bool n
  | 0 => fun _ _ => ()
  | n+1 => fun (a s : Bool × Word Bool n) => (Bool.xor a.1 s.1,mask a.2 s.2)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

def branch (U : Word Bool (n+1) → Submodule F V) (b : Bool) (i : Word Bool n) :
    Submodule F V :=
  if b then U (false,i) ⊓ U (true,i) else U (false,i) ⊔ U (true,i)

def path : {n : ℕ} → (Word Bool n → Submodule F V) → Word Bool n → Submodule F V
  | 0 => fun U _ => U ()
  | n+1 => fun U (a : Bool × Word Bool n) => path (branch U a.1) a.2

def direction (U : Word Bool n → Submodule F V) (a s : Word Bool n) : Submodule F V :=
  path U (mask a s)

theorem step (U : Word Bool (n+1) → Submodule F V) (a s : Bool) (v w : Word Bool n) :
    direction U (a,v) (s,w) = direction (branch U (Bool.xor a s)) v w := rfl

end CST2.TensorMask
#print axioms CST2.TensorMask.step
