import OnlineWrites

/-! One bound for the union over reported openings. The adaptive
strategy and the accumulated file run inside one experiment. No
count of possible transcripts or of proposed items is charged. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineBound
open FramedKey JointCodec FlowOwner FlowCore PhaseKeys GateReceipt
open IssueCall FlowSupplyLog IssueClaim ConcreteTrace OnlineAsk OnlineMenu
open TensorProfile GeneratedSetup JointSpace JointProgram FlowSupplyReplay
set_option maxHeartbeats 6200000
set_option maxRecDepth 22000

variable {P R D I S B Z F L C : Type} {l : Label} {t n m p : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)} {u : Family}
    {stage : P → StageId (profile u p)}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (ops : D → Ask l labels stage)
    (fit : ∀ j, (PadKey.padded l (labels.gate j)).length ≤ t)
    (menu : I → Entry l labels u p stage S B Z F L C n m)

open OnlineFile OnlineRun
variable (decode : S → List Bool → B → Option (OpeningFile.Row F n ⊕ Z))
    (choose : Choose ops) (propose : Log ops → List I)
    [Nonempty (K P R)] [DecidableEq (K P R)]

open OnlineWrites
variable {H : Type} [Fintype (K P R)] [CharP F p] (hp : GeneratedSetup.Prime p)
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (a b : ℕ) (ht : t ≤ 2^128) (child : B → Bool → digest)
    (k : Key) (code : BearRun.Numbering F p u)

include ht in
theorem unfiltered (law : conform ops fit menu propose) (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan stage (OnlineAsk.source ops choose propose) a b)
      (OnlineMenu.failure menu decode child (BearRun.parse hp k code l t)) <
      (875020/1000000)*t/WorkBudget.K := by
  have eq := funext fun z => propext
    (OnlineMenu.exact_event menu decode child (BearRun.parse hp k code l t) z)
  rw [← eq]
  exact FlowCertified.paper hp plan fit stage _ a b ht child k code _
    (OnlineWrites.unfiltered ops fit menu decode choose propose a b plan ht law) hab lo

include ht in
theorem cumulative (law : conform ops fit menu propose) (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan stage
      (OnlineAsk.source ops choose (file ops propose)) a b)
      (OnlineMenu.failure menu decode child (BearRun.parse hp k code l t)) <
      (875020/1000000)*t/WorkBudget.K :=
  OnlineBound.unfiltered ops fit menu decode choose _ hp plan a b ht child k code
    (present ops fit menu propose law) hab lo

include ht in
theorem bound (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan stage
      (OnlineAsk.source ops choose (output ops fit menu propose)) a b)
      (OnlineMenu.failure menu decode child (BearRun.parse hp k code l t)) <
      (875020/1000000)*t/WorkBudget.K :=
  OnlineBound.unfiltered ops fit menu decode choose _ hp plan a b ht child k code
    (compliant ops fit menu propose) hab lo

include ht in
theorem agreement [DecidableEq S] (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan stage
      (OnlineAsk.source ops choose (output ops fit menu propose)) a b)
      (fun z => ¬ BearAgreement.consistent (OnlineMenu.format menu decode)
        (BearRun.parse hp k code l t) child z) < (875020/1000000)*t/WorkBudget.K :=
  FlowCertified.agreement hp plan fit stage _ a b ht child k code _
    (OnlineWrites.writes ops fit menu decode choose propose a b plan ht) hab lo

end CST2.OnlineBound
#print axioms CST2.OnlineBound.unfiltered
#print axioms CST2.OnlineBound.cumulative
#print axioms CST2.OnlineBound.bound
#print axioms CST2.OnlineBound.agreement
