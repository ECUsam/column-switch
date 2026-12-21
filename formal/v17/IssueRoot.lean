import IssueWrites

/-! Discharge the V10 insertion obligation for a static comparison
schedule. Both top-level events refer to the unmodified raw packet. -/
open scoped Classical
noncomputable section
namespace CST2.IssueRoot
open IssueWrites
open FramedKey JointCodec FlowOwner FlowCore PhaseKeys GateReceipt
open IssueClaim IssueCall IssueCursor TensorProfile GeneratedSetup
open FlowSupplyLog FlowSupplyReplay JointSpace JointProgram ConcreteTrace
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000

variable {P R S B Z F L C : Type} {l : Label} {t n m p : ℕ}
    {u : Family} {labels : GateTape.Labels P (Ordinary R t)}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    {stage : P → StageId (profile u p)}
    [Nonempty (K P R)] [DecidableEq (K P R)]
    (fit : ∀ q, (PadKey.padded l (labels.gate q)).length ≤ t)
    {x : World F u} (pkt : OpeningFile.Packet S B Z F L C n m p u x)
    (layout : IssueTurnList.Layout pkt.input.tail)
    (decode : S → List Bool → B → Option (OpeningFile.Row F n ⊕ Z))
    (xs : List (Line l labels stage)) (ps : List (Probe l labels stage))

variable {H : Type} (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (a b : ℕ) (ht : t ≤ 2^128)
    (spec : Schedule fit pkt layout xs ps)

include spec in
theorem certified : FlowCertified.Writes plan fit stage (source xs) a b ht (IssueRaw.format pkt decode) :=
  IssueWrites.writes fit pkt layout decode xs ps spec (World F u)
    (FlowLedger.aux plan (FlowDraw.driver (source xs)) a b ht) a b

variable [CharP F p] [Fintype (K P R)]
    (hp : GeneratedSetup.Prime p) (child : B → Bool → digest)
    (k : Key) (code : BearRun.Numbering F p u)

include spec ht in
theorem paper (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan stage (source xs) a b)
      (OpeningEvent.event (IssueRaw.format pkt decode) (BearRun.parse hp k code l t) child) <
      (875020/1000000)*t/WorkBudget.K :=
  FlowCertified.paper hp plan fit stage (source xs) a b ht child k code (IssueRaw.format pkt decode)
    (certified fit pkt layout decode xs ps plan a b ht spec) hab lo

include spec ht in
theorem agreement [DecidableEq S] (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan stage (source xs) a b)
      (fun z => ¬BearAgreement.consistent (IssueRaw.format pkt decode)
        (BearRun.parse hp k code l t) child z) < (875020/1000000)*t/WorkBudget.K :=
  FlowCertified.agreement hp plan fit stage (source xs) a b ht child k code (IssueRaw.format pkt decode)
    (certified fit pkt layout decode xs ps plan a b ht spec) hab lo

end CST2.IssueRoot
#print axioms CST2.IssueRoot.certified
#print axioms CST2.IssueRoot.paper
#print axioms CST2.IssueRoot.agreement
