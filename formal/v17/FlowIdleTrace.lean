import AuditProgram

/-! Pull the original program to the independent cells directly.
The sample equivalence depends only on the tree, program and rate
partition. It does not require a codec for the tree coordinates. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowIdleTrace
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath TreeMachine
open JointSpace FramedProfile CheckedLog JointProgram JointLedger AuditProgram
set_option maxHeartbeats 1100000
set_option maxRecDepth 16500

variable {X H S B U K : Type} {t : ℕ} {l : Label}
    [Fintype X] [Nonempty X] [Nonempty U]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)

def context (w : executions (Cells plan c ht owner)) :=
  ((law plan c l ht).out (JointProgram.sample plan c ht owner w)).context

def result (w : executions (Cells plan c ht owner)) : End S B U :=
  ⟨context plan c ht owner w,_,
    TreeMachine.lines (TreeProgram.machine (planOn plan c ht owner)) (coins plan c ht owner w)⟩

theorem stamped (w : executions (Cells plan c ht owner)) :
    result plan c ht owner w =
    (law plan c l ht).out (JointProgram.sample plan c ht owner w) := by
  refine FramedLayout.equal_end (result plan c ht owner w)
    ((law plan c l ht).out (JointProgram.sample plan c ht owner w)) rfl ?_
  obtain ⟨v,hv⟩ := JointProgram.records plan c ht owner w
  rw [hv]
  exact JointPlan.rows plan (atRest owner) (coins plan c ht owner w)

variable [DecidableEq K]

theorem raw [Fintype (Index K t)] [∀ j, Fintype (Cells plan c ht owner j)] :
    RawTrace.Run xorRate t (result plan c ht owner) (JointProgram.edges plan c ht owner)
      ∅ (program plan c) univ := by
  let f := arrange (group owner) (read owner X (Bank plan c l ht))
    (fun _ => JointCount.aux (JointLedger.aux plan c ht))
  exact StreamPull.everywhere (FramedLayout.project f) (FramedLayout.regular f)
    (law plan c l ht).trace (fun w => ⟨stamped plan c ht owner w,rfl⟩)

theorem graph [Fintype (Index K t)] [∀ j, Fintype (Cells plan (logged c) ht owner j)]
    (w : executions (Cells plan (logged c) ht owner)) :
    (context plan (logged c) ht owner w).1 = JointProgram.edges plan (logged c) ht owner w :=
  AuditTrace.exactLog report (raw plan (logged c) ht owner)
    (convert (AuditProgram.records plan c)) w (mem_univ w)

end CST2.FlowIdleTrace
#print axioms CST2.FlowIdleTrace.stamped
#print axioms CST2.FlowIdleTrace.raw
#print axioms CST2.FlowIdleTrace.graph
