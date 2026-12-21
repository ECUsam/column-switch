import FlowReplay
import FlowResult

/-! Instantiate replay in the finite joint sample, after selecting the
same tree and work coins as the program. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowActual
open GateReceipt JointCodec FramedKey FlowOwner PermPath ConcreteTrace
open JointSpace TreeMachine JointProgram FlowCore FlowHistory
set_option maxHeartbeats 3000000
set_option maxRecDepth 13600
variable {P R X V U H S B : Type} {l : Label} {t : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)} [Nonempty (K P R)]
    [Fintype X] [Nonempty X] [Nonempty U]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (g : Driver l labels V U) (a b : ℕ) (ht : t ≤ 2^128)

abbrev command (X : Type) := AuditProgram.logged (FlowCore.code (X:=X) g a b)
abbrev Y := Cells plan (command g a b X) ht (owner l labels)

def file (w : executions (Y plan g a b ht)) : U :=
  ((law plan (command g a b X) l ht).out
    (JointProgram.sample plan (command g a b X) ht (owner l labels) w)).context.2

theorem actual (w : executions (Y plan g a b ht)) :
    Replay g a w t (start g a b) ∅ (file plan g a b ht w)
      (JointProgram.edges plan (command g a b X) ht (owner l labels) w) := by
  let c := command g a b X
  let o := owner l labels
  let A := laws plan c l ht
  let p := JointProgram.sample plan c ht o w
  let r := JointSpace.actual o w
  let i := JointCoin.part A r p
  have he := JointCoin.at_branch A r p (JointProgram.chosen plan c ht o w)
  have hr : ∀ (k : K P R) (m : ℕ) (fit : m+1 ≤ KeyWords.size l t (wire labels k))
      (j : Fin (m+1)) (z : PadKey.Block × Capacity),
      PermLog.Trace xorRate ((A r).graph i) z (PadKey.reversePath l (wire labels k,j.val)) →
      FlowOwner.read l labels k fit (w (idx k)) j = z.1 := by
    intro k m fit j z path
    apply FlowOwner.trace l labels plan c ht k fit w j
    change PermLog.Trace _ ((JointCoin.merge A).graph p) z _
    rw [he.2]
    exact path
  change Replay g a w t (start g a b) ∅
    ((JointCoin.merge A).out p).context.2 ((JointCoin.merge A).graph p)
  rw [he.1,he.2]
  exact FlowReplay.history g a w (stamped plan r) (fun z => z.context.2) (fun _ => rfl) hr
      t (start g a b) (A r).trace (mem_univ i) (by simp [start];omega)

theorem returned (w : executions (Y plan g a b ht)) :
    g.output (GateOrder.state (machine g a X (Bank plan (command g a b X) l ht)) w t
      (start g a b)).2 = file plan g a b ht w :=
  FlowResult.output g a w (actual plan g a b ht w)

end CST2.FlowActual
#print axioms CST2.FlowActual.actual
#print axioms CST2.FlowActual.returned
