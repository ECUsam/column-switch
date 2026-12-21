import OnlineWrites
import PrefixStable

/-! The output file contains exactly the entries admitted when they
were proposed. No subsequent answer can retroactively validate a
proposal. The equivalence is with actual clock times, including stops. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineTimeline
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

open OnlineRun OnlineWrites OnlineFile GateOrder
variable (choose : Choose ops) (propose : Log ops → List I)
    [Nonempty (K P R)] (X A : Type) (a b : ℕ)

abbrev g := FlowDraw.driver (OnlineAsk.source ops choose (output ops fit menu propose))
abbrev M := machine (g ops fit menu choose propose) a X A
abbrev initial := start (g ops fit menu choose propose) a b

variable (w : ∀ j, Cell l labels X A j)

def history (d : ℕ) :=
  (state (M ops fit menu choose propose X A a) w d (initial ops fit menu choose propose a b)).2

theorem clock (d : ℕ) (i : I) :
    let h := history ops fit menu choose propose X A a b w
    i ∈ output ops fit menu propose (h d) ↔
      ∃ j ≤ d, i ∈ propose (h j) ∧ matchesAt ops fit menu (h j) i := by
  let ctrl := M ops fit menu choose propose X A a
  let init := initial ops fit menu choose propose a b
  let h := history ops fit menu choose propose X A a b w
  let add := check ops fit menu propose
  suffices aux : i ∈ file ops add (h d) ↔ ∃ j ≤ d, i ∈ add (h j) by
    simp only [add,check_iff] at aux
    exact aux
  induction d with
  | zero =>
    simp only [Nat.le_zero,exists_eq_left]
    rfl
  | succ d ih =>
    have move : h (d+1) = h d ∨ ∃ e, h (d+1) = e :: h d := by
      change (state ctrl w (d+1) init).2 = _ ∨ ∃ e, (state ctrl w (d+1) init).2 = _
      rw [FlowSupplyLog.advance]
      cases pick : ctrl.pick (state ctrl w d init) with
      | none => exact Or.inl rfl
      | some k =>
        obtain ⟨q,_,rfl,act⟩ := OnlineRun.fetch ops choose (output ops fit menu propose) X A a pick
        exact .inr ⟨_,OnlineRun.update ops choose (output ops fit menu propose) X A a act (w _)⟩
    have step : i ∈ file ops add (h (d+1)) ↔
        i ∈ file ops add (h d) ∨ i ∈ add (h (d+1)) := by
      rcases move with eq|⟨e,eq⟩
      · rw [eq]
        exact ⟨Or.inl,fun z => z.elim id (fun hi => ih.mpr ⟨d,le_rfl,hi⟩)⟩
      · rw [eq,OnlineFile.append,List.mem_append]
    rw [step,ih]
    constructor
    · rintro (⟨j,le,ok⟩|ok)
      · exact ⟨j,Nat.le_succ_of_le le,ok⟩
      · exact ⟨_,le_rfl,ok⟩
    · rintro ⟨j,le,ok⟩
      by_cases last : j = d+1
      · exact .inr (last ▸ ok)
      · exact .inl ⟨j,by omega,ok⟩

variable [DecidableEq (K P R)]

theorem stable (v : ∀ j, Cell l labels X A j) {d j : ℕ} (le : j ≤ d)
    (agree : ∀ k ∈ FreshOrder.keys (M ops fit menu choose propose X A a) w d
      (initial ops fit menu choose propose a b), w k = v k) :
    let h := history ops fit menu choose propose X A a b
    h w j = h v j ∧ choose (h w j) = choose (h v j) ∧
      output ops fit menu propose (h w j) = output ops fit menu propose (h v j) := by
  have e := congrArg Prod.snd (PrefixStable.through _ _ _ _ agree le).1
  exact ⟨e,congrArg choose e,congrArg (output ops fit menu propose) e⟩

variable {H : Type} (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (ht : t ≤ 2^128)

omit [DecidableEq (K P R)] in
theorem actual (v : executions (FlowLedger.tape plan (g ops fit menu choose propose) a b ht)) (i : I) :
    let h := history ops fit menu choose propose (World F u)
      (FlowLedger.aux plan (g ops fit menu choose propose) a b ht) a b v
    i ∈ FlowActual.file (FuelTree.plan plan a b) (g ops fit menu choose propose) a b ht v ↔
      ∃ j ≤ t, i ∈ propose (h j) ∧ matchesAt ops fit menu (h j) i := by
  rw [← FlowActual.returned]
  exact clock ops fit menu choose propose (World F u)
    (FlowLedger.aux plan (g ops fit menu choose propose) a b ht) a b v t i

end CST2.OnlineTimeline
#print axioms CST2.OnlineTimeline.clock
#print axioms CST2.OnlineTimeline.stable
#print axioms CST2.OnlineTimeline.actual
