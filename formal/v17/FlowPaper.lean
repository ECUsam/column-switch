import FlowLedger
import FlowLocal
import FlowIdle
import BearAgreement

/-! A bounded controller in the joint permutation experiment. The
only proof about returns is a local rule over the first-answer book.
The sampled output, graph, stream visits and bills are all derived. -/
open scoped Classical
noncomputable section
namespace CST2.FlowPaper
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace WorkNumbers JointProgram TensorProfile GeneratedSetup
open JointCodec FlowOwner FlowCore FlowLedger BearRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 24400

variable {F L H S B U P V A C R Z : Type} {t a b e h : ℕ} {l : Label}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {labels : GateTape.Labels P (Ordinary R t)}
    [Nonempty U] [Nonempty (K P R)] [DecidableEq (K P R)] [Fintype (K P R)]
    {p : ℕ} {u : Family} [CharP F p] (hp : GeneratedSetup.Prime p)
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (g : Driver l labels V U) (a b : ℕ) (ht : t ≤ 2^128)
    (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (stage : P → PhaseKeys.StageId (profile u p))
    (child : B → Bool → digest) (k : Key) (code : Numbering F p u)
    (d : OpeningFile.Format U A S B Z F L C e h p u)
    (parser : PhaseDeskRates.Parser (State V) (FlowLedger.codec plan g a b ht fit stage) (profile u p))
    (emitted : ∀ w : ConcreteTrace.executions (tape plan g a b ht),
      FlowLocal.Ready d (g.output (GateOrder.state (exec plan g a b ht) w t (start g a b)).2)
        (FlowSupply.supply (exec plan g a b ht) (start g a b) w (FlowLedger.codec plan g a b ht fit stage)
          (rates plan g a b ht fit stage) (GeneratedSetup.registered hp u) parser t))

include emitted in
theorem complete (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (program (FuelTree.plan plan a b) (FlowActual.command g a b (World F u)))
      (OpeningEvent.event d (BearRun.parse hp k code l t) child) <
      (875020/1000000)*t/WorkBudget.K := by
  let capped := FuelTree.plan plan a b
  let c := FlowActual.command g a b (World F u)
  let own := owner l labels
  let _ : ∀ j, Fintype (Cells capped c ht own j) := by
    intro j
    let _ : Fintype (StreamGroup.Cell (group own) j) :=
      Fintype.ofInjective Subtype.val Subtype.val_injective
    let _ : Fintype (StreamGroup.Cell (group own) j → PadKey.Block) := by
      infer_instance
    let _ : Fintype (JointProgram.Bank capped c l ht) := by
      let g := JointCoin.index (laws capped c l ht)
      let r := Classical.arbitrary (Coins (World F u) t)
      exact Fintype.ofInjective (fun b => g.symm (r,b)) fun _ _ h =>
        congrArg Prod.snd (g.symm.injective h)
    let _ : Fintype (Side l t (K P R) (World F u) (JointProgram.Bank capped c l ht) j) :=
      JointSpace.side j
    unfold Cells JointSpace.Y
    infer_instance
  let _ : ∀ j, Nonempty (Cells capped c ht own j) := by
    intro j
    unfold Cells JointSpace.Y
    infer_instance
  let hr := GeneratedSetup.registered hp u
  let D := FlowLedger.codec plan g a b ht fit stage
  let M := exec plan g a b ht
  let s := start g a b
  let price := rates plan g a b ht fit stage
  let desk := PhaseDesk.desk M s D (PhaseDeskRates.dispatch D price hr parser) t
  let bundle := FlowLedger.book plan g a b ht fit stage hab hr child
  refine FlowIdle.paper capped (FlowCore.code g a b) ht own bundle (JointSelect.addr l t k)
    (BearRun.split u) (sampler hp u code) d hp (cardinal hp code) desk ?_ lo
  intro w x _
  have eq : g.output (GateOrder.state M w t s).2 =
      OpeningLift.file capped (FlowCore.code g a b) ht own w :=
    FlowActual.returned capped g a b ht w
  rw [← eq]
  intro j pkt he hl ha
  have seen := emitted w x j pkt he hl ha
  exact PhaseVisit.compile M s D _ w t _
    (FlowSupplyNeed.visits M s D price hr parser w le_rfl seen)

variable (rules : FlowLocal.Rules (exec plan g a b ht) (start g a b) (fun s => g.output s.2)
      (FlowLedger.codec plan g a b ht fit stage) (rates plan g a b ht fit stage)
      (GeneratedSetup.registered hp u) parser d)

include rules in
theorem paper (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (program (FuelTree.plan plan a b) (FlowActual.command g a b (World F u)))
      (OpeningEvent.event d (BearRun.parse hp k code l t) child) <
      (875020/1000000)*t/WorkBudget.K :=
  complete hp plan g a b ht fit stage child k code d parser
    (fun w => FlowLocal.supplied _ _ _ _ _ _ _ _ rules w t) hab lo

include rules in
theorem agreement [DecidableEq S] (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (program (FuelTree.plan plan a b) (FlowActual.command g a b (World F u)))
      (fun z => ¬BearAgreement.consistent d (BearRun.parse hp k code l t) child z) <
      (875020/1000000)*t/WorkBudget.K := by
  have he := funext fun z => propext (BearAgreement.exact_event d (BearRun.parse hp k code l t) child z)
  rw [he]
  exact paper hp plan g a b ht fit stage child k code d parser rules hab lo

end CST2.FlowPaper
#print axioms CST2.FlowPaper.complete
#print axioms CST2.FlowPaper.paper
#print axioms CST2.FlowPaper.agreement
