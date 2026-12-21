import OpeningBound
import FlowIdleRun

/-! Bound the same decoded opening event when auxiliary tree cells are
idle in the stream machine. The graph comes from the logged program;
the selected setup and script obligations use the actual successful
file index. No alignment certificate is required for idle coordinates. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FlowIdle
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram TensorProfile GeneratedSetup PathOpening JointLedger
open AuditProgram
set_option maxHeartbeats 2500000
set_option maxRecDepth 17800

variable {F L H S B U K P V A C R : Type} {t a b : ℕ} {l : Label}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    [Nonempty U] [DecidableEq K]
    {p : ℕ} {u : Family}
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (c : Other (Private (World F u)) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan (logged c) ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan (logged c) ht owner)}
    (book : FlowIdleBook.Checks plan (logged c) ht owner M s D (profile u p))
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
  let f := SamplerRead.pick owner addr e plan (logged c) ht P₀
  let skip := fun w => ¬Lists (GeneratedBridge.rows u f) p u w
  let R := OpeningRun.reader addr e P₀ d
  let ctx := FlowIdleTrace.context plan (logged c) ht owner
  have ready (w : executions (Cells plan (logged c) ht owner)) (i : OpeningFile.Index d)
      (hi : R.complete (ctx w) i) (good : ¬ skip w) :
      setupOK (OpeningFile.tr d i) ∧ ((opening (OpeningFile.tr d i)).accept →
        PhaseBuild.Reads M s D desk w t (OpeningFile.tr d i)) := by
    have parsed : ReadGraph.parse addr e P₀ (JointProgram.edges plan (logged c) ht owner w) =
        some i.seed := by
      rw [← FlowIdleTrace.graph plan c ht owner w]
      exact hi.2
    have hx := ReadGraph.sound addr e P₀ _ _ parsed
    have eq : (f w).1 = i.seed := SamplerRead.read owner addr e plan (logged c) ht P₀ w i.seed hx
    have lists := SamplerRead.lists u p f w i.seed eq (of_not_not good)
    refine ⟨RawProfile.valid (TensorProfile.head (OpeningFile.cols d i) lists.1
      (GeoSetup.large (GeneratedSetup.field hp q))),?_⟩
    intro ha
    have h := localReads w i.seed parsed
    have result : i.result = OpeningLift.file plan c ht owner w := hi.1
    rw [← result] at h
    exact h i.ix (OpeningFile.get d i) (OpeningFile.unpacked d i) lists ha
  exact FlowIdleRun.bound plan (logged c) ht owner book lo R skip
    (GeneratedBridge.rate p hp q u f) desk
    (fun w i hi good => (ready w i hi good).1)
    (fun w i hi good ha => Classical.choice (PhaseBuild.compile M s D desk w (t:=t)
      (OpeningFile.tr d i) ((ready w i hi good).2 ha)))

end CST2.FlowIdle
#print axioms CST2.FlowIdle.paper
