import FlowHistory

/-! Recover the exact operational history on an occupied branch.
No global compatibility of the two interpreters is assumed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowReplay
open GateReceipt JointCodec FramedKey FlowOwner PermPath ConcreteTrace
open JointSpace TreeMachine JointProgram FlowCore FlowHistory
set_option maxHeartbeats 3000000
set_option maxRecDepth 13600
variable {P R X V U B : Type} {l : Label} {t : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)} [Nonempty (K P R)]
    (g : Driver l labels V U) (a : ℕ) (w : executions (Cell l labels X B))
variable {Ω W : Type} {out : Ω → W} {logs : Ω → Graph} {i : Ω}
    (f : Graph × U → W) (get : W → U) (inv : ∀ v, get (f v) = v.2)
    (rates : ∀ (k : K P R) (m : ℕ) (fit : m+1 ≤ KeyWords.size l t (wire labels k))
      (j : Fin (m+1)) (z : PadKey.Block × Capacity),
      PermLog.Trace xorRate (logs i) z (PadKey.reversePath l (wire labels k,j.val)) →
      FlowOwner.read l labels k fit (w (idx k)) j = z.1)

include inv rates in
theorem history (n : ℕ) (s : State V) {G : Graph} {q : Finset Ω}
   (tr : RawTrace.Run xorRate t out logs G
     (JointReturn.map f (AuditLog.track G (FlowCore.run g a (JointSpace.actual (owner l labels) w).1 n s))) q)
   (hi : i ∈ q) (cap : G.card+s.1 ≤ t) :
   Replay g a w n s G (get (out i)) (logs i) := by
  induction n generalizing s G q with
  | zero =>
    rw [FlowCore.run,AuditLog.track,JointReturn.map] at tr
    cases tr with
    | done emit =>
      rw [(emit i hi).1,inv,(emit i hi).2]
      exact .zero
  | succ n ih =>
    have fee := FlowCore.cost g a s
    rw [FlowCore.run] at tr
    cases h : instruction g a s with
    | halt =>
      simp only [h,AuditLog.track,JointReturn.map] at tr
      cases tr with
      | done emit =>
        rw [(emit i hi).1,inv,(emit i hi).2]
        exact .halt h
    | tree j next =>
      simp only [h] at tr
      exact .tree h (ih (s.1,next (w (.inl (some j))).2) tr hi cap)
    | work d j next =>
      simp only [h] at tr
      exact .work h (ih (s.1-1,next (w (task d j)).2) tr hi (by dsimp;omega))
    | frame k m fit next =>
      simp only [h] at tr
      rw [h,FlowCore.price] at fee
      obtain ⟨v,H,r,sub,bd,prod,hi',cont⟩ := FlowFrame.synchronized l (wire labels k) m tr hi (by omega)
      obtain ⟨_,home,_⟩ := RawBuild.compile cont
      have sub' : H ⊆ logs i := PermSteps.sublog xorRate (PermCells.final_log home hi').1
      have ev : FlowOwner.read l labels k fit (w (idx k)) = v := by
        funext j
        obtain ⟨z,path,eq⟩ := prod j
        rw [Nat.zero_add] at path
        exact (rates k m fit j z (PermLog.mono xorRate sub' path)).trans eq
      subst v
      exact .frame h sub bd prod (ih (s.1-((PadKey.padded l (wire labels k)).length+m),
        next (FlowOwner.read l labels k fit (w (idx k)))) cont hi' (by dsimp;omega))

end CST2.FlowReplay
#print axioms CST2.FlowReplay.history
