import FlowSupplyReplay
import OpeningLift
import PhaseVisit
import FlowSupplyNeed

/-! Check only actual decodes of accepted slots with list hypotheses.
The replay invariant concerns the current control state and first-answer
book, independently of both future machine steps and the final tape. -/
open scoped Classical
noncomputable section
namespace CST2.FlowLocal
open FlowSupplyLog WorkNumbers PhaseDeskRates TensorProfile GeneratedSetup PathOpening
set_option maxHeartbeats 4700000
set_option maxRecDepth 16200

variable {F L H S B U J P A C R : Type} {a b p : ℕ} {u : Family}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]

def Ready (d : OpeningFile.Format U A S B R F L C a b p u) (z : U)
    (supply : FlowNeedBase.Supply J) : Prop :=
  ∀ x, ∀ j : Fin (d.items z).length, ∀ v,
    d.unpack ((d.items z).get j) x = some v →
    Lists (StreamPaper.direct F u) p u x → (opening (HeadRead.read v.input)).accept →
    FlowNeed.Need supply (HeadRead.read v.input)

variable [DecidableEq J] {Y : J → Type} {r : Profile} (M : FreshOrder.Machine Y H)
    (s : H) (f : H → U) (D : GatePath.Codec P Y) (rates : Rates D r)
    (hr : r ∈ profiles) (parser : Parser H D r)
    (d : OpeningFile.Format U A S B R F L C a b p u)

structure Rules where
  Inv : H → Book Y H → Prop
  initial : Inv s (empty Y H)
  miss : ∀ h L, Inv h L → ∀ k, M.pick h = some k → L k = none →
      ∀ y : Y k, Inv (M.step h k y) (record L k h y)
  hit : ∀ h L, Inv h L → ∀ k, M.pick h = some k → ∀ h₀ y, L k = some (h₀,y) →
      Inv (M.step h k y) L
  finish : ∀ h L, Inv h L → Ready d (f h) (FlowSupply.fromBook D rates hr parser L)

variable (rules : Rules M s f D rates hr parser d) (w : ∀ j, Y j) (t : ℕ)

include rules in
theorem supplied :
    Ready d (f (GateOrder.state M w t s)) (FlowSupply.supply M s w D rates hr parser t) :=
  FlowSupplyReplay.emit M s D rates hr parser rules.Inv rules.initial rules.miss rules.hit
    (fun h S => Ready d (f h) S) rules.finish w t

include rules in
theorem checked [∀ j, Nonempty (Y j)] :
    ∀ x, ∀ j : Fin (d.items (f (GateOrder.state M w t s))).length, ∀ v,
    d.unpack ((d.items (f (GateOrder.state M w t s))).get j) x = some v →
    Lists (StreamPaper.direct F u) p u x → (opening (HeadRead.read v.input)).accept →
    PhaseBuild.Reads M s D (PhaseDesk.desk M s D (dispatch D rates hr parser) t)
      w t (HeadRead.read v.input) := by
  intro x j v he hl ha
  have h := supplied M s f D rates hr parser d rules w t x j v he hl ha
  exact PhaseVisit.compile M s D _ w t _ (FlowSupplyNeed.visits M s D rates hr parser w le_rfl h)

end CST2.FlowLocal
#print axioms CST2.FlowLocal.supplied
#print axioms CST2.FlowLocal.checked
