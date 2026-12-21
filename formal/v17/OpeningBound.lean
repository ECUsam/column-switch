import OpeningLift
import OpeningEvent
import PhaseBuild

/-! Bound failure on the actual enumerated finite file. Only successful
decodes of a real slot need phase evidence. In particular there is no
default transcript, graph equality, parse, column or setupOK premise. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.OpeningBound
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram TensorProfile GeneratedSetup PathOpening JointLedger
open AuditProgram
set_option maxHeartbeats 920000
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
    (book : Checks plan (logged c) ht owner M s D (profile u p))
    [Fintype (Index K t)]
    [∀ j, Fintype (Cells plan (logged c) ht owner j)]
    [∀ j, Nonempty (Cells plan (logged c) ht owner j)]
    {W : Type} [Fintype W] [Nonempty W] {n m : ℕ}
    (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))
    (P₀ : LimbProduct.Schedule W (World F u))
    (d : OpeningFile.Format U A S B R F L C a b p u)

variable [CharP F p] (hp : GeneratedSetup.Prime p) (q : Fintype.card F = p^2)
    (desk : PhaseKeys.Desk D (profile u p))

include hp q in
theorem paper
    (localReads : OpeningLift.Obligations plan c ht owner addr e P₀ d
      (fun w o => PhaseBuild.Reads M s D desk w t o)) (lo : 1 ≤ t) :
    PermBridge.mass t (program plan (logged c))
      (OpeningEvent.event d (ReadGraph.parse addr e P₀) book.child) <
      (875020/1000000)*t/WorkBudget.K := by
  have he := funext fun z => propext (OpeningEvent.exact_event d (ReadGraph.parse addr e P₀) book.child z).symm
  refine lt_of_eq_of_lt (congrArg (PermBridge.mass t (program plan (logged c))) he) ?_
  exact StreamPaper.paper p u plan (logged c) ht owner book addr e P₀ hp q
    (OpeningRun.reader addr e P₀ d) desk
    (fun w i hi => ⟨i.seed,((OpeningRun.iff_parsed plan c ht owner book addr e P₀ d w i).mp hi).2⟩)
    (fun w i hi x hx good _ ha => Classical.choice
      (PhaseBuild.compile M s D desk w (t:=t) (OpeningFile.tr d i)
        (OpeningLift.observed plan c ht owner book addr e P₀ d
          (fun w o => PhaseBuild.Reads M s D desk w t o) localReads w i hi x hx good ha)))
    (OpeningRun.columns plan c ht owner book addr e P₀ d) lo

end CST2.OpeningBound
#print axioms CST2.OpeningBound.paper
