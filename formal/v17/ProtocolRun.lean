import OpeningBound
import AuditBookProfile
import PhaseVisit
import PhaseDeskProof

/-! Local payment records and visits to a state-only decoder suffice.
The gate profile is fixed by the field and the selected code family. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ProtocolRun
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram TensorProfile GeneratedSetup PathOpening JointLedger
open AuditProgram
set_option maxHeartbeats 1800000
set_option maxRecDepth 16200

variable {F L H S B U K P V A C R : Type} {t a b : ℕ} {l : Label}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    [Nonempty U] [DecidableEq K]
    {p : ℕ} {u : Family}
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (c : Other (Private (World F u)) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan (logged c) ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan (logged c) ht owner)}
    (ev : AuditBookJoint.Evidence plan (logged c) ht owner M s D)
    [Fintype (Index K t)]
    [∀ j, Fintype (Cells plan (logged c) ht owner j)]
    [∀ j, Nonempty (Cells plan (logged c) ht owner j)]
    {W : Type} [Fintype W] [Nonempty W] {n m : ℕ}
    (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))
    (P₀ : LimbProduct.Schedule W (World F u))
    (d : OpeningFile.Format U A S B R F L C a b p u)

variable [CharP F p] (hp : GeneratedSetup.Prime p) (q : Fintype.card F = p^2)
    (rates : PhaseDeskRates.Rates D (profile u p))
    (select : PhaseDeskRates.Parser V D (profile u p))


def Visited :=
  OpeningLift.Obligations plan c ht owner addr e P₀ d
    (fun w o => PhaseVisit.Reads M s D (PhaseDeskRates.dispatch D rates (GeneratedSetup.registered hp u) select) w t o)

include q in
theorem paper (steps : Visited plan c ht owner addr e P₀ d hp rates select (M:=M) (s:=s))
    (lo : 1 ≤ t) :
    PermBridge.mass t (program plan (logged c))
      (OpeningEvent.event d (ReadGraph.parse addr e P₀) ev.child) <
      (875020/1000000)*t/WorkBudget.K := by
  refine OpeningBound.paper plan c ht owner (AuditBookProfile.checks plan (logged c) ht owner hp u ev)
    addr e P₀ d hp q (PhaseDesk.desk M s D (PhaseDeskRates.dispatch D rates (GeneratedSetup.registered hp u) select) t) ?_ lo
  intro w x hx j r hr hl ha
  exact PhaseVisit.compile M s D (PhaseDeskRates.dispatch D rates (GeneratedSetup.registered hp u) select) w t _ (steps w x hx j r hr hl ha)

end CST2.ProtocolRun
#print axioms CST2.ProtocolRun.paper
