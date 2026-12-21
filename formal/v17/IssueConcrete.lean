import IssuePrice
import IssueLive

/-! Fixed-opening comparison instance. The format, typed draws,
setup comparison, pricing and file insertion proof are constructed
together. No per-execution receipt or insertion assumption remains. -/
open scoped Classical
noncomputable section
namespace CST2.IssueConcrete
open IssueBear
open FramedKey JointCodec FlowOwner GateReceipt IssueCall TensorProfile GeneratedSetup
open IssueRoute IssueBank IssueSchedule JointSpace ConcreteTrace
set_option maxHeartbeats 6300000
set_option maxRecDepth 24000

variable {S B Z F L C : Type} {t n p : ℕ} {l : Label} {u : Family}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {names : Names t} {q : Routes} {x : World F u}
    (fit : ∀ j, (PadKey.padded l (names.gate j)).length ≤ t)
    (hp : GeneratedSetup.Prime p) (code : BearRun.Numbering F p u)
    (size : n+1 ≤ KeyWords.size l t (wire names IssueRoute.setup))
    (pkt : OpeningFile.Packet S B Z F L C 5 14 p u x)
    (layout : IssueTurnList.Layout pkt.input.tail)
    (localProof : IssuePrice.Local pkt layout)
    (samplers : IssuePrice.codecs pkt layout localProof l names q)
    (sep : Function.Injective (taskOf q))
    (pass : ∀ j, (low (q j).digest).val < (IssueProtocol.rate u p j).2)


abbrev lines := script fit hp code size pkt layout (IssuePrice.table pkt layout localProof samplers)

variable {H : Type} (decode : S → List Bool → B → Option (OpeningFile.Row F 5 ⊕ Z))
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (a b : ℕ) (ht : t ≤ 2^128)

include sep pass in
theorem writes :
    FlowCertified.Writes plan fit (IssueProtocol.stage u p)
      (source (lines fit hp code size pkt layout localProof samplers)) a b ht
      (IssueRaw.format pkt decode) :=
  IssueBear.certified fit hp code size pkt layout (IssuePrice.table pkt layout localProof samplers)
    sep pass decode plan a b ht

include sep in
theorem output_iff (w : ConcreteTrace.executions (FlowLedger.tape plan
    (FlowDraw.driver (source (lines fit hp code size pkt layout localProof samplers))) a b ht)) :
    let xs := lines fit hp code size pkt layout localProof samplers
    let g := FlowDraw.driver (source xs)
    let bank := FlowLedger.aux plan g a b ht
    FlowActual.file (FuelTree.plan plan a b) g a b ht w = [()] ↔
      29 ≤ t ∧ (xs.map IssueLive.fee).sum ≤ t-a-b ∧
        ∀ c ∈ xs, Good (World F u) bank c (w (key c)) := by
  let xs := lines fit hp code size pkt layout localProof samplers
  let g := FlowDraw.driver (source xs)
  let bank := FlowLedger.aux plan g a b ht
  have eq : xs.length = 29 := IssueBear.length fit hp code size pkt layout _ sep
  have h := IssueLive.iff_success xs (World F u) bank a b w
  rw [eq] at h
  dsimp only
  rw [← FlowActual.returned]
  exact h

variable [CharP F p] (child : B → Bool → digest)

include sep pass ht in
theorem paper (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan (IssueProtocol.stage u p)
      (source (lines fit hp code size pkt layout localProof samplers)) a b)
      (OpeningEvent.event (IssueRaw.format pkt decode)
        (BearRun.parse hp (wire names IssueRoute.setup) code l t) child) <
      (875020/1000000)*t/WorkBudget.K :=
  FlowCertified.paper hp plan fit _ _ a b ht child _ code _
    (writes fit hp code size pkt layout localProof samplers sep pass decode plan a b ht) hab lo

include sep pass ht in
theorem agreement [DecidableEq S] (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan (IssueProtocol.stage u p)
      (source (lines fit hp code size pkt layout localProof samplers)) a b)
      (fun z => ¬BearAgreement.consistent (IssueRaw.format pkt decode)
        (BearRun.parse hp (wire names IssueRoute.setup) code l t) child z) <
      (875020/1000000)*t/WorkBudget.K :=
  FlowCertified.agreement hp plan fit _ _ a b ht child _ code _
    (writes fit hp code size pkt layout localProof samplers sep pass decode plan a b ht) hab lo

end CST2.IssueConcrete
#print axioms CST2.IssueConcrete.writes
#print axioms CST2.IssueConcrete.output_iff
#print axioms CST2.IssueConcrete.paper
#print axioms CST2.IssueConcrete.agreement
