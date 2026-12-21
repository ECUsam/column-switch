import AuditTrace
import JointActual

/-! Read-only recording is a refinement of the entire mixed tree
and permutation program. The recorded graph is its actual final graph. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditProgram
open JointProgram JointSpace PermPath TreeMachine CheckedLog ConcreteTrace
open JointLedger FramedKey StreamFramed
set_option maxHeartbeats 3300000
set_option maxRecDepth 16500

theorem convert {A W : Type} {d d' : DecidableEq A} {r : W → Finset (A × A)}
    {G : Finset (A × A)} {c : PermProgram.Program A W}
    (h : @AuditTrace.records A W d r G c) : @AuditTrace.records A W d' r G c := by
  rw [Subsingleton.elim d' d]
  exact h

variable {U X S B H K P V : Type} {t : ℕ} {l : Label} [Nonempty U]
    [Fintype X] [Nonempty X] (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)

def logged (z : Other (Private X) digest t) : Query (Graph × U) :=
  AuditLog.track ∅ (c z)

def report (z : End S B (Graph × U)) := z.context.1

omit [Nonempty U] in
theorem records : AuditTrace.records report ∅ (program plan (logged c)) := by
  rw [program,AuditTrace.records]
  intro i
  exact AuditTrace.logged report (stamped plan i) (fun _ => rfl) ∅ (c i.1)

variable [DecidableEq K]
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan (logged c) ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan (logged c) ht owner)}
    {r : WorkNumbers.Profile}
    (book : Checks plan (logged c) ht owner M s D r)
    [Fintype (Index K t)] [∀ j, Fintype (Cells plan (logged c) ht owner j)]

theorem graph (w : executions (Cells plan (logged c) ht owner)) :
    (context plan (logged c) ht owner book w).1 =
      JointProgram.edges plan (logged c) ht owner w := by
  have tr := FramedProfile.trace (ledger plan (logged c) ht owner book)
    (context plan (logged c) ht owner book) (law plan (logged c) l ht)
    (layout plan (logged c) ht owner book)
  refine AuditTrace.exactLog report tr ?_ w (mem_univ w)
  exact convert (records plan c)

end CST2.AuditProgram
#print axioms CST2.AuditProgram.records
#print axioms CST2.AuditProgram.graph
#print axioms CST2.AuditProgram.convert
