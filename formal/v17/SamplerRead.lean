import JointStream
import GeneratedRates

/-! Read just the words used by a completed setup. The unused suffix
is never required to have a path in the actual graph. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.SamplerRead
open StreamFramed StreamGroup FramedKey JointSpace JointProgram ConcreteTrace
open PermPath TreeMachine TensorProfile GeneratedSetup
set_option maxRecDepth 10200
set_option maxHeartbeats 3800000

variable {X B W K H S U : Type} {m n t : ℕ} {l : Label}
    (owner : Address l t → K)
    (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))

def Seen (G : Graph) (k : ℕ) (hk : k ≤ n*m) (v : Fin k → W) :=
  ∀ a, let i : Fin n × Fin m := finProdFinEquiv.symm (Fin.castLE hk a)
       ∃ z, PermLog.Trace xorRate G z (PadKey.reversePath l (addr i.1).val) ∧
         e z.1 i.2 = v a

variable [Fintype X] [Nonempty X] [Nonempty U]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128)

theorem observed (w : executions (Cells plan c ht owner))
    (k : ℕ) (hk : k ≤ n*m) (v : Fin k → W)
    (h : Seen addr e (JointProgram.edges plan c ht owner w) k hk v) :
    LimbCutoff.take hk (JointStream.words owner addr e w) = v := by
  funext a
  let i : Fin n × Fin m := finProdFinEquiv.symm (Fin.castLE hk a)
  obtain ⟨z,tr,eq⟩ := h a
  have good := JointStream.traced owner addr e plan c ht w i.1 i.2 z tr
  have pos : finProdFinEquiv (i.1,i.2) = Fin.castLE hk a := finProdFinEquiv.apply_symm_apply _
  rw [pos] at good
  exact good.symm.trans eq

variable [Fintype W] [Nonempty W] (P : LimbProduct.Schedule W X)
def Parsed (G : Graph) (x : X) : Prop :=
  ∃ k, ∃ hk : k ≤ n*m, ∃ v : Fin k → W, Seen addr e G k hk v ∧
    LimbSampling.run k (LimbProduct.program P) v = some x

abbrev Extra (addr : Fin n ↪ Address l t) (m : ℕ) (W X K B : Type) :=
  (Fin (n*m) → W) × JointStream.Rest (K:=K) addr X B

def pick : executions (Cells plan c ht owner) ≃
    X × Extra addr m W X K (Bank plan c l ht) :=
  (JointStream.complete owner addr e (Bank plan c l ht) P).choose

theorem read (w : executions (Cells plan c ht owner)) (x : X)
    (h : Parsed addr e P (JointProgram.edges plan c ht owner w) x) :
    (pick owner addr e plan c ht P w).1 = x := by
  obtain ⟨k,hk,v,seen,ok⟩ := h
  apply (JointStream.complete owner addr e (Bank plan c l ht) P).choose_spec w k hk
  rw [observed owner addr e plan c ht w k hk v seen]
  exact ok

variable {F Ω E : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]
theorem point (u : Family) (f : Ω ≃ World F u × E) (w : Ω) (x : World F u)
    (h : (f w).1 = x) :
    let a := GeneratedBridge.rows u f
    let b := tables u (GeneratedRates.unit (World F u))
    a.head w = b.head x ∧ a.mid w = b.mid x ∧ a.last w = b.last x := by
  subst x
  cases u <;> exact ⟨rfl,rfl,rfl⟩

theorem lists (u : Family) (p : ℕ) (f : Ω ≃ World F u × E) (w : Ω) (x : World F u)
    (h : (f w).1 = x) (good : Lists (GeneratedBridge.rows u f) p u w) :
    Lists (tables u (GeneratedRates.unit (World F u))) p u x := by
  obtain ⟨h₁,h₂,h₃⟩ := point u f w x h
  unfold Lists at *
  rwa [h₁,h₂,h₃] at good

end CST2.SamplerRead
#print axioms CST2.SamplerRead.observed
#print axioms CST2.SamplerRead.read
#print axioms CST2.SamplerRead.point
#print axioms CST2.SamplerRead.lists
