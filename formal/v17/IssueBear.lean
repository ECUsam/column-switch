import IssueRoot
import IssueSchedule

/-! Fixed packed 5+14 opening. The first instruction actually reads
the public setup key in the compiled program, checking the seed
with the selected field numbering before reading the anchor. -/
open scoped Classical
noncomputable section
namespace CST2.IssueBear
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
    (tab : Table l names u p q (IssueRaw.tests pkt layout))
    (sep : Function.Injective (taskOf q))
    (pass : ∀ j, (low (q j).digest).val < (IssueProtocol.rate u p j).2)

def init (seed : World F u) : Call l names u p :=
  .frame IssueRoute.setup n size (fun v =>
    ReadGraphFramesSetup.sample (BearRun.split u) (BearRun.sampler hp u code) v = some seed)

def script := calls fit tab (init hp code size x)

include sep in
theorem length : (script fit hp code size pkt layout tab).length = 29 :=
  IssueSchedule.count fit tab sep _ rfl

include sep pass in
theorem schedule :
    IssueWrites.Schedule fit pkt layout (script fit hp code size pkt layout tab) (IssueBank.list tab) where
  order := IssueBank.order tab
  live := IssueSchedule.live tab pass
  distinct := IssueBank.distinct tab
  calls := List.subset_cons_of_subset _ (List.Subset.refl _)
  fresh := IssueSchedule.unique fit tab sep _ rfl

variable {H : Type} (decode : S → List Bool → B → Option (OpeningFile.Row F 5 ⊕ Z))
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (a b : ℕ) (ht : t ≤ 2^128)

include sep pass in
theorem certified :
    FlowCertified.Writes plan fit (IssueProtocol.stage u p)
      (source (script fit hp code size pkt layout tab)) a b ht (IssueRaw.format pkt decode) :=
  IssueRoot.certified fit pkt layout decode _ _ plan a b ht
    (schedule fit hp code size pkt layout tab sep pass)

end CST2.IssueBear
#print axioms CST2.IssueBear.length
#print axioms CST2.IssueBear.schedule
#print axioms CST2.IssueBear.certified
