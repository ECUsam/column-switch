import FlowPaper
import FlowUse
import FlowInsert

/-! The original failed-opening event for a controller with typed
draws. The only local proof object concerns new records, including
possible initial output. It never quantifies over terminal success. -/
open scoped Classical
noncomputable section
namespace CST2.FlowCertified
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
    (fit : ∀ p, (PadKey.padded l (labels.gate p)).length ≤ t)
    (stage : P → PhaseKeys.StageId (profile u p))
    (src : FlowDraw.Source l labels stage V U) (a b : ℕ) (ht : t ≤ 2^128)
    (child : B → Bool → digest) (k : Key) (code : Numbering F p u)
    (d : OpeningFile.Format U A S B Z F L C e h p u)

abbrev Compiled :=
  program (FuelTree.plan plan a b) (FlowActual.command (FlowDraw.driver src) a b (World F u))

def Writes : Prop :=
  let g := FlowDraw.driver src
  let bank := aux plan g a b ht
  FlowInsert.Writes (exec plan g a b ht) (start g a b) (fun s => src.output s.2) d t
    (FlowUse.supply src (World F u) bank fit)

theorem paper (cert : Writes plan fit stage src a b ht d) (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (Compiled plan stage src a b)
      (OpeningEvent.event d (BearRun.parse hp k code l t) child) <
      (875020/1000000)*t/WorkBudget.K := by
  let g := FlowDraw.driver src
  let bank := aux plan g a b ht
  let parser := FlowDraw.parser src (World F u) bank fit
  let hr := GeneratedSetup.registered hp u
  refine FlowPaper.complete hp plan g a b ht fit stage child k code d parser ?_ hab lo
  intro w
  exact FlowInsert.checked (exec plan g a b ht) (start g a b) (fun s => src.output s.2)
    (FlowLedger.codec plan g a b ht fit stage) (rates plan g a b ht fit stage)
    hr parser d t (FlowUse.supply src (World F u) bank fit) cert
    (fun L => FlowUse.sound src (World F u) bank fit L hr) w

theorem agreement [DecidableEq S] (cert : Writes plan fit stage src a b ht d)
    (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (Compiled plan stage src a b)
      (fun z => ¬BearAgreement.consistent d (BearRun.parse hp k code l t) child z) <
      (875020/1000000)*t/WorkBudget.K := by
  have he := funext fun z => propext (BearAgreement.exact_event d (BearRun.parse hp k code l t) child z)
  rw [he]
  exact paper hp plan fit stage src a b ht child k code d cert hab lo

end CST2.FlowCertified
#print axioms CST2.FlowCertified.paper
#print axioms CST2.FlowCertified.agreement
