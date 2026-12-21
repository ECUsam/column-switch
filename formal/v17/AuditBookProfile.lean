import AuditBookJoint
import GeneratedSetup

/-! The two registered tensor profiles use the local ledger interface directly. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditBookProfile
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram TensorProfile
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {X H S B U K P V : Type} {t : ℕ} {l : Label} {p : ℕ}
    [Fintype X] [Nonempty X] [Nonempty U] [DecidableEq K]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan c ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan c ht owner)}

variable (hp : GeneratedSetup.Prime p) (u : Family)
    (ev : AuditBookJoint.Evidence plan c ht owner M s D)

def checks : JointLedger.Checks plan c ht owner M s D (profile u p) :=
  AuditBookJoint.checks plan c ht owner ⟨ev, GeneratedSetup.registered hp u⟩

include hp ev in
theorem registered : Nonempty (JointLedger.Checks plan c ht owner M s D (profile u p)) :=
  ⟨checks plan c ht owner hp u ev⟩

end CST2.AuditBookProfile
#print axioms CST2.AuditBookProfile.registered
