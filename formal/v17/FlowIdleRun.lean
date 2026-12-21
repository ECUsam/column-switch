import FlowIdleBook
import FlowIdleTrace
import FlowIdleCore

/-! Specialize the causal estimate to the tree program and the joint
sample partition. The only use of a wire injection is on keys carrying
the stream predicate in IssuedKeys.Seen. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowIdleRun
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace FramedProfile CheckedLog WorkNumbers JointProgram JointLedger PathOpening
set_option maxHeartbeats 1900000
set_option maxRecDepth 17400

variable {X H S B U K P V : Type} {t : ℕ} {l : Label} {r : Profile}
    [Fintype X] [Nonempty X] [Nonempty U] [DecidableEq K]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan c ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan c ht owner)}
    (book : FlowIdleBook.Checks plan c ht owner M s D r)

include book in
theorem count (w : executions (Cells plan c ht owner)) :
    (GateTiming.run M s D t w).keys.card ≤ (JointProgram.edges plan c ht owner w).card :=
  IssuedKeys.count M s D l _ w _ (book.addr w)
    ((GateTape.message_inj l book.labels).comp book.serial.injective)
    (book.first w) ((law plan c l ht).times _).1

theorem roots (w : executions (Cells plan c ht owner)) :
    (TreeMachine.rows (TreeProgram.machine (planOn plan c ht owner))
      (coins plan c ht owner w)).length ≤ (GateTiming.run M s D t w).keys.card + book.extra w :=
  TreeProgram.bound (planOn plan c ht owner) (coins plan c ht owner w)
    (TreeSpent.close _ book.record _ (book.close w))

variable [Fintype (Index K t)]
  [∀ j, Fintype (Cells plan c ht owner j)]
  [∀ j, Nonempty (Cells plan c ht owner j)]
  {F L C I Z : Type} [Field F] [Fintype F] [Field L] [Algebra F L]
  [Fintype L] [Fintype C] {a b : ℕ}

@[instance_reducible] def enumerate {J : Type} [Fintype J] [DecidableEq J] (Z : J → Type)
    [∀ j, Fintype (Z j)] (g : Option (Fin t) ↪ J) : Fintype (TreeSlots.Rest Z g) := by
  unfold TreeSlots.Rest
  infer_instance

theorem bound (lo : 1 ≤ t) (R : Reader U I S B Z F L C a b)
    (skip : executions (Cells plan c ht owner) → Prop)
    (rate : ProductAverage.prob skip ≤ r.setup) (desk : PhaseKeys.Desk D r)
    (head : ∀ w i, R.complete (FlowIdleTrace.context plan c ht owner w) i → ¬skip w →
      setupOK (R.transcript (FlowIdleTrace.context plan c ht owner w) i))
    (steps : ∀ w i, R.complete (FlowIdleTrace.context plan c ht owner w) i → ¬skip w →
      (opening (R.transcript (FlowIdleTrace.context plan c ht owner w) i)).accept →
      PhaseHook.Script M s D desk w t
        (entries (R.transcript (FlowIdleTrace.context plan c ht owner w) i))) :
    PermBridge.mass t (program plan c) (fun z => failed R book.child z = true) <
      (875020/1000000)*t/WorkBudget.K := by
  let _ := enumerate (Cells plan c ht owner) (slot K t)
  exact FlowIdleCore.bound (M:=M) (s:=s) (D:=D)
    (TreeProgram.machine (planOn plan c ht owner)) (coins plan c ht owner)
    (FlowIdleTrace.context plan c ht owner) (program plan c)
    (JointProgram.edges plan c ht owner) (FlowIdleTrace.raw plan c ht owner)
    book.child book.extra book.hr lo ht (roots plan c ht owner book)
    (count plan c ht owner book) book.budget R skip rate desk head steps

end CST2.FlowIdleRun
#print axioms CST2.FlowIdleRun.count
#print axioms CST2.FlowIdleRun.roots
#print axioms CST2.FlowIdleRun.bound
