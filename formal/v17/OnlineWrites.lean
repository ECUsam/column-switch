import OnlineFile

/-! A raw insertion result. Conformity is a statement purely about
typed question and answer syntax. It never quantifies over a random
tape, a first-use book, a verified path, or a terminal event. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineWrites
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

variable (X A : Type)

theorem support {s : State (Log ops)} {L' : Ledger ops X A}
    (inv : Right ops choose propose X A s L') (i : I) (ok : matchesAt ops fit menu s.2 i) :
    FlowInsert.Made (OnlineMenu.format menu decode)
      (FlowUse.supply (OnlineAsk.source ops choose propose) X A fit L') i := by
  apply made menu decode i
  apply IssueLayout.cover _ Probe.key Probe.claim (menu i).distinct
  intro v hv
  apply OnlineSeen.paid _ X A L' fit v ((menu i).live v hv)
  intro c hc
  exact inv.1 c (ok c (List.mem_flatMap.mpr ⟨v,hv,hc⟩))

variable (a b : ℕ)

theorem at_prefix (law : conform ops fit menu propose) {j s L'}
    (path : Reach (ctrl ops choose propose X A a)
      (start (FlowDraw.driver (OnlineAsk.source ops choose propose)) a b) j s L') :
    ∀ i ∈ propose s.2, FlowInsert.Made (OnlineMenu.format menu decode)
      (FlowUse.supply (OnlineAsk.source ops choose propose) X A fit L') i :=
  fun i hi => support ops fit menu decode choose propose X A
    (invariant ops choose propose X A a b path) i (law s.2 i hi)

theorem raw (law : conform ops fit menu propose) :
    FlowInsert.Writes (ctrl ops choose propose X A a)
      (start (FlowDraw.driver (OnlineAsk.source ops choose propose)) a b)
      (fun s => propose s.2) (OnlineMenu.format menu decode) t
      (FlowUse.supply (OnlineAsk.source ops choose propose) X A fit) where
  initial := by
    intro i hi _
    exact (OnlineFile.empty ops fit menu i (law [] i hi)).elim
  put := by
    intro j _ s L' path k pick y _ i hi _
    have inv := invariant ops choose propose X A a b path
    have new := OnlineRun.step ops choose propose X A a inv pick y
    exact support ops fit menu decode choose propose X A new i (law _ i hi)

variable {H : Type} (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (ht : t ≤ 2^128)

theorem unfiltered (law : conform ops fit menu propose) :
    FlowCertified.Writes plan fit stage (OnlineAsk.source ops choose propose) a b ht
      (OnlineMenu.format menu decode) :=
  raw ops fit menu decode choose propose (World F u)
    (FlowLedger.aux plan (FlowDraw.driver (OnlineAsk.source ops choose propose)) a b ht) a b law

def output := file ops (check ops fit menu propose)

omit [Nonempty (K P R)] [DecidableEq (K P R)] in
theorem compliant : conform ops fit menu (output ops fit menu propose) :=
  present ops fit menu _ (checked ops fit menu propose)

theorem writes :
    FlowCertified.Writes plan fit stage (OnlineAsk.source ops choose (output ops fit menu propose))
      a b ht (OnlineMenu.format menu decode) :=
  unfiltered ops fit menu decode choose _ a b plan ht (compliant ops fit menu propose)

end CST2.OnlineWrites
#print axioms CST2.OnlineWrites.support
#print axioms CST2.OnlineWrites.at_prefix
#print axioms CST2.OnlineWrites.raw
#print axioms CST2.OnlineWrites.unfiltered
#print axioms CST2.OnlineWrites.compliant
#print axioms CST2.OnlineWrites.writes
