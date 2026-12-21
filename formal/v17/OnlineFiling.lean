import OnlineBound
import OnlineTimeline
import OnlineLive
import OnlineEmbed

/-! The family interpreter uses the history to choose its own commands.
There is no assumed pointwise insertion property. A catalog entry needs
only the static link from its packet draws to its transcript rows. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineFiling
open FramedKey JointCodec FlowOwner FlowCore PhaseKeys GateReceipt
open IssueCall FlowSupplyLog IssueClaim ConcreteTrace OnlineAsk OnlineMenu
open TensorProfile GeneratedSetup JointSpace JointProgram FlowSupplyReplay
set_option maxHeartbeats 6200000
set_option maxRecDepth 22000

variable {P R D I S B Z F L C : Type} {l : Label} {t n m p : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)} {u : Family}
    {stage : P → StageId (profile u p)}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (fit : ∀ j, (PadKey.padded l (labels.gate j)).length ≤ t)
    (menu : I → Entry l labels u p stage S B Z F L C n m)

open OnlineFile OnlineRun
variable (decode : S → List Bool → B → Option (OpeningFile.Row F n ⊕ Z))
    (xs : I → List (Line l labels stage))
    (includeAll : ∀ i, (menu i).probes.flatMap (IssueGate.expand fit) ⊆ xs i)
    (propose : OnlineFamily.Hist xs → List I)
    [Nonempty (K P R)] [DecidableEq (K P R)]

open OnlineWrites
variable {H : Type} [Fintype (K P R)] [CharP F p] (hp : GeneratedSetup.Prime p)
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (a b : ℕ) (ht : t ≤ 2^128) (child : B → Bool → digest)
    (k : Key) (code : BearRun.Numbering F p u)
open OnlineFamily

omit [Nonempty (K P R)] [DecidableEq (K P R)] [Fintype (K P R)] [CharP F p] in
include includeAll in
theorem syntax_ok : conform (cmd xs) fit menu (emit xs propose) := by
  intro h i hi c hc
  exact ((completed xs propose h i).mp hi).2.2 c (includeAll i hc)

abbrev controller := OnlineAsk.source (cmd xs) (select xs) (file (cmd xs) (emit xs propose))

omit [Fintype (K P R)] [CharP F p] in
include includeAll in
theorem writes : FlowCertified.Writes plan fit stage (controller xs propose) a b ht
    (OnlineMenu.format menu decode) :=
  OnlineWrites.unfiltered (cmd xs) fit menu decode (select xs) _ a b plan ht
    (present _ _ _ _ (syntax_ok fit menu xs includeAll propose))

include includeAll ht in
theorem bound (hab : a+b ≤ t) (lo : 1 ≤ t) :
    PermBridge.mass t (FlowCertified.Compiled plan stage (controller xs propose) a b)
      (OnlineMenu.failure menu decode child (BearRun.parse hp k code l t)) <
      (875020/1000000)*t/WorkBudget.K :=
  OnlineBound.cumulative (cmd xs) fit menu decode (select xs) _ hp plan a b ht child k code
    (syntax_ok fit menu xs includeAll propose) hab lo

omit [Fintype (K P R)] [CharP F p] [DecidableEq (K P R)] in
include includeAll in
theorem returned (X A : Type) (w : ∀ j, Cell l labels X A j) (i : I) :
    let g := FlowDraw.driver (controller xs propose)
    let h := fun d => (GateOrder.state (machine g a X A) w d (start g a b)).2
    i ∈ g.output (h t) ↔ ∃ j ≤ t, i ∈ emit xs propose (h j) := by
  have law := syntax_ok fit menu xs includeAll propose
  have eq := OnlineTimeline.clock (cmd xs) fit menu (select xs) (emit xs propose) X A a b w t i
  have rm : output (cmd xs) fit menu (emit xs propose) = file (cmd xs) (emit xs propose) := by
    unfold output
    rw [unchanged _ _ _ _ law]
  unfold OnlineTimeline.history OnlineTimeline.M OnlineTimeline.initial OnlineTimeline.g at eq
  rw [rm] at eq
  exact eq.trans (exists_congr (fun j => and_congr_right (fun _ =>
    and_iff_left_of_imp (law _ i))))

omit [Fintype (K P R)] [CharP F p] [DecidableEq (K P R)] in
include includeAll in
theorem survives (X A : Type) (w : ∀ j, Cell l labels X A j) (i : I)
    (causal : Causal xs) (fresh : ((xs i).map IssueCall.key).Nodup)
    (good : ∀ c ∈ xs i, Good X A c (w (IssueCall.key c)))
    (ticks : (xs i).length ≤ t) (funds : ((xs i).map IssueLive.fee).sum ≤ t-a-b)
    (put : ∀ h : Hist xs, h.length = (xs i).length → fits xs h i → i ∈ propose h) :
    let g := FlowDraw.driver (controller xs propose)
    i ∈ g.output (GateOrder.state (machine g a X A) w t (start g a b)).2 := by
  apply (returned fit menu xs includeAll propose a b X A w i).mpr
  let g := FlowDraw.driver (controller xs propose)
  let h := (GateOrder.state (machine g a X A) w (xs i).length (start g a b)).2
  have reached : h.length = (xs i).length ∧ fits xs h i :=
    OnlineLive.complete xs (file (cmd xs) (emit xs propose)) X A a w causal i fresh good _ funds
  refine ⟨(xs i).length,ticks,?_⟩
  change i ∈ emit xs propose h
  rw [OnlineFamily.emit,List.mem_filter]
  exact ⟨put h reached.1 reached.2,decide_eq_true ⟨reached.1.symm.le,reached.2⟩⟩

end CST2.OnlineFiling
#print axioms CST2.OnlineFiling.syntax_ok
#print axioms CST2.OnlineFiling.writes
#print axioms CST2.OnlineFiling.bound
#print axioms CST2.OnlineFiling.returned
#print axioms CST2.OnlineFiling.survives
