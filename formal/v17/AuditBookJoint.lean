import AuditBookMarks
import AuditBookWire
import JointBook

/-! Assemble the joint ledger from per-step charges, registrations
and fresh-slot wire evidence. The tape, batches and permutation log
are indexed by the very execution used by the joint experiment. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditBookJoint
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram JointLedger
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {X H S B U K P V : Type} {t : ℕ} {l : Label} {r : Profile}
    [Fintype X] [Nonempty X] [Nonempty U] [DecidableEq K]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan c ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan c ht owner)}

structure Evidence (M : FreshOrder.Machine (Cells plan c ht owner) V) (s : V)
    (D : GatePath.Codec P (Cells plan c ht owner)) where
  R : Type
  labels : GateTape.Labels P R
  serial : Index K t ↪ GateCodec.Input P R
  kinds : ∀ k, GateCodec.decode (serial k) = D.decode k
  child : B → Bool → digest
  record : AuditBookMarks.Record (planOn plan c ht owner)
  pay : executions (Cells plan c ht owner) → Fin t → AuditBook.Ticket AuditBookWire.Edge t
  log : ∀ w, AuditBookWire.Log (pay w) (JointProgram.edges plan c ht owner w)
  issue : ∀ w (i : Fin t) k, GatePath.fresh M s w i.val k → GateReceipt.stream (D.decode k) →
    AuditBookWire.Assigned (log w) i l (JointWire.key labels (serial k))
  work : ∀ w (i : Fin t) d u, GatePath.fresh M s w i.val (D.work d u) →
    pay w i = AuditBook.grind i
  tree : ∀ w, AuditBookMarks.Schedule (planOn plan c ht owner) (coins plan c ht owner w)
    (pay w) (fun i => GateReceipt.stream (GatePath.slot M s w D i.val))

structure Local (M : FreshOrder.Machine (Cells plan c ht owner) V) (s : V)
    (D : GatePath.Codec P (Cells plan c ht owner)) (r : Profile)
    extends Evidence plan c ht owner M s D where
  hr : r ∈ profiles

variable (a : Local plan c ht owner M s D r)
    (w : executions (Cells plan c ht owner))

def extra := (AuditBook.extras (a.pay w) t).card

theorem budget : (TreeProgram.machine (planOn plan c ht owner)).m (coins plan c ht owner w) +
    (JointProgram.edges plan c ht owner w).card + extra plan c ht owner a w +
    (GateTiming.run M s D t w).work.card ≤ t := by
  apply AuditBook.budget (a.pay w) _ _ (AuditBookWire.history (a.log w))
    (AuditBookMarks.reads _ _ _ _ (a.tree w))
  intro i hi
  obtain ⟨d,u,hw⟩ := (mem_filter.mp hi).2
  exact a.work w i d u ((GatePath.at_work M s w D i.val d u).mp hw)

theorem close : TreeSpent.Closed (planOn plan c ht owner) (AuditBookMarks.book _ a.record)
    (coins plan c ht owner w) (GateTiming.run M s D t w).keys (extra plan c ht owner a w) :=
  AuditBookMarks.closed _ a.record _ _ _ (a.tree w)

theorem first : IssuedKeys.Seen M s D l (GateTape.message l a.labels ∘ a.serial) w
    (JointProgram.edges plan c ht owner w) (JointWire.addr (t:=t) a.labels M s a.serial w) :=
  AuditBookWire.first (a.log w) a.labels M s D a.serial w l a.kinds (a.issue w)

def checks : JointLedger.Checks plan c ht owner M s D r where
  hr := a.hr
  R := a.R
  labels := a.labels
  serial := a.serial
  kinds := a.kinds
  addr := JointWire.addr (t:=t) a.labels M s a.serial
  first := first plan c ht owner a
  record := AuditBookMarks.book _ a.record
  child := a.child
  extra := extra plan c ht owner a
  close := close plan c ht owner a
  budget := budget plan c ht owner a

include a in
theorem ledger_exists : Nonempty (JointLedger.Checks plan c ht owner M s D r) :=
  ⟨checks plan c ht owner a⟩

end CST2.AuditBookJoint
#print axioms CST2.AuditBookJoint.budget
#print axioms CST2.AuditBookJoint.close
#print axioms CST2.AuditBookJoint.first
#print axioms CST2.AuditBookJoint.ledger_exists
