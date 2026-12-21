import OnlineFiling

/-! A full family of packed 5+14 Bear openings. Each entry may
have its own seed claim, raw packet, codecs and work receipts. The
program selects questions and records inside the experiment. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineBear
open FramedKey JointCodec FlowOwner FlowCore PhaseKeys GateReceipt
open IssueCall FlowSupplyLog IssueClaim ConcreteTrace OnlineAsk OnlineMenu
open TensorProfile GeneratedSetup JointSpace JointProgram OnlineFamily
open IssueRoute
set_option maxHeartbeats 6800000
set_option maxRecDepth 24000

variable {t n p : ℕ} {l : Label} {names : Names t} {u : Family}

structure Opening (l : Label) (names : Names t) (u : Family) (p : ℕ)
    (S B Z F L C : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
    [Fintype L] [Fintype C] where
  seed : World F u
  packet : OpeningFile.Packet S B Z F L C 5 14 p u seed
  layout : IssueTurnList.Layout packet.input.tail
  localProof : IssuePrice.Local packet layout
  route : Routes
  samplers : IssuePrice.codecs packet layout localProof l names route
  pass : ∀ j, (low (route j).digest).val < (IssueProtocol.rate u p j).2

variable {I S B Z F L C H : Type}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (fit : ∀ j, (PadKey.padded l (names.gate j)).length ≤ t)
    (hp : GeneratedSetup.Prime p) (code : BearRun.Numbering F p u)
    (size : n+1 ≤ KeyWords.size l t (wire names IssueRoute.setup))
    (family : I → Opening l names u p S B Z F L C)

def menu (i : I) := OnlineMenu.bear (family i).packet (family i).layout
    (family i).localProof (family i).samplers (family i).pass

def scripts (i : I) := IssueBear.script fit hp code size (family i).packet
    (family i).layout (IssuePrice.table _ _ (family i).localProof (family i).samplers)

theorem covers (i : I) :
    (menu family i).probes.flatMap (IssueGate.expand fit) ⊆ scripts fit hp code size family i :=
  List.subset_cons_of_subset _ (List.Subset.refl _)

theorem count (i : I) (sep : Function.Injective (taskOf (family i).route)) :
    (scripts fit hp code size family i).length = 29 :=
  IssueBear.length fit hp code size _ _ _ sep

variable (decode : S → List Bool → B → Option (OpeningFile.Row F 5 ⊕ Z))
    (propose : Hist (scripts fit hp code size family) → List I)
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (a b : ℕ) (ht : t ≤ 2^128)

abbrev program := OnlineFiling.controller (scripts fit hp code size family) propose

theorem writes :
    FlowCertified.Writes plan fit (IssueProtocol.stage u p)
      (program fit hp code size family propose) a b ht (OnlineMenu.format (menu family) decode) :=
  OnlineFiling.writes fit (menu family) decode _ (covers fit hp code size family) propose plan a b ht

variable [CharP F p] (child : B → Bool → digest)

include ht in
theorem bound (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan (IssueProtocol.stage u p)
      (program fit hp code size family propose) a b)
      (OnlineMenu.failure (menu family) decode child
        (BearRun.parse hp (wire names IssueRoute.setup) code l t)) <
      (875020/1000000)*t/WorkBudget.K :=
  OnlineFiling.bound fit (menu family) decode _ (covers fit hp code size family) propose
    hp plan a b ht child _ code hab lo

omit [CharP F p] in
theorem survives (i : I) (sep : Function.Injective (taskOf (family i).route))
    (causal : Causal (scripts fit hp code size family))
    (w : executions (FlowLedger.tape plan
      (FlowDraw.driver (program fit hp code size family propose)) a b ht))
    (good : ∀ c ∈ scripts fit hp code size family i,
      Good (World F u) (FlowLedger.aux plan
        (FlowDraw.driver (program fit hp code size family propose)) a b ht) c (w (IssueCall.key c)))
    (ticks : 29 ≤ t)
    (funds : ((scripts fit hp code size family i).map IssueLive.fee).sum ≤ t-a-b)
    (put : ∀ h : Hist (scripts fit hp code size family), h.length = 29 →
      fits (scripts fit hp code size family) h i → i ∈ propose h) :
    i ∈ FlowActual.file (FuelTree.plan plan a b)
      (FlowDraw.driver (program fit hp code size family propose)) a b ht w := by
  rw [← FlowActual.returned]
  have fresh := (IssueBear.schedule fit hp code size (family i).packet (family i).layout
    (IssuePrice.table _ _ (family i).localProof (family i).samplers) sep (family i).pass).fresh
  have len := count fit hp code size family i sep
  exact OnlineFiling.survives fit (menu family) _ (covers fit hp code size family) propose
    a b (World F u) (FlowLedger.aux plan
      (FlowDraw.driver (program fit hp code size family propose)) a b ht) w i causal fresh good
    (len.symm ▸ ticks) funds (fun h eq => put h (eq.trans len))

end CST2.OnlineBear
#print axioms CST2.OnlineBear.covers
#print axioms CST2.OnlineBear.count
#print axioms CST2.OnlineBear.writes
#print axioms CST2.OnlineBear.bound
#print axioms CST2.OnlineBear.survives
