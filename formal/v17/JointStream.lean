import JointSelect
import JointSetupSpace
import JointBook
import SetupProduct

/-! A setup stream may visit any fixed, distinct framed addresses.
At these addresses the materialized word tape agrees with the actual
trace. The completion randomizer is only used off successful prefixes. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointStream
open StreamFramed StreamGroup FramedKey JointSpace JointProgram ConcreteTrace
open PermPath TreeMachine
set_option maxRecDepth 9300
set_option maxHeartbeats 2300000

variable {A X Z T B W K H S U : Type} {m n t : ℕ} {l : Label}

def move (e : A ≃ W × Z) : ((A × X) × T) ≃ ((W × X) × Z × T) where
  toFun v := (((e v.1.1).1,v.1.2),(e v.1.1).2,v.2)
  invFun v := ((e.symm (v.1.1,v.2.1),v.1.2),v.2.2)
  left_inv v := by simp
  right_inv v := by simp

variable (owner : Address l t → K)
    (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))

abbrev Rest (K : Type) (addr : Fin n ↪ Address l t) (X B : Type) :=
  ({i : Address l t // i ∉ Set.range addr} → PadKey.Block) × JointSetupSpace.Rest l t X K B

def source (X B : Type) : executions (Y owner X B) ≃
    ((Fin (n*m) → W) × X) × Rest (K:=K) addr X B :=
  (JointSetupSpace.iso owner X B).trans (move (JointSelect.iso addr e))

def words (w : executions (Y owner X B)) := (source owner addr e X B w).1.1

theorem lookup (w : executions (Y owner X B)) (i : Fin n) (b : Fin m) :
    words owner addr e w (finProdFinEquiv (i,b)) =
      e (collect (group owner) (read owner X B) w (addr i)) b :=
  JointSelect.lookup addr e (JointSetupSpace.iso owner X B w).1.1 i b

variable [Fintype W] [Nonempty W] [Fintype X] [Nonempty X]

theorem complete (B : Type) (p : LimbProduct.Schedule W X) :
    ∃ f : executions (Y owner X B) ≃ X × (Fin (n*m) → W) × Rest (K:=K) addr X B,
      ∀ w k (hk : k ≤ n*m) x,
        LimbSampling.run k (LimbProduct.program p) (LimbCutoff.take hk (words owner addr e w)) =
          some x → (f w).1 = x :=
  SetupProduct.completed p _ (source owner addr e X B)

variable [Nonempty U]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128)
    (w : executions (Cells plan c ht owner))

omit [Fintype W] [Nonempty W] in
theorem traced (i : Fin n) (b : Fin m) (z : PadKey.Block × Capacity)
    (h : PermLog.Trace xorRate (edges plan c ht owner w) z (PadKey.reversePath l (addr i).val)) :
    e z.1 b = words owner addr e w (finProdFinEquiv (i,b)) := by
  obtain ⟨he,eq⟩ := (law plan c l ht).read (JointProgram.sample plan c ht owner w)
    (addr i).val.1 (addr i).val.2 z h
  rw [lookup,eq]
  rfl

end CST2.JointStream
#print axioms CST2.JointStream.lookup
#print axioms CST2.JointStream.complete
#print axioms CST2.JointStream.traced
