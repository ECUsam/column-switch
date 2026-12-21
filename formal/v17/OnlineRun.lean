import OnlineSeen
import FlowSupplyReplay

/-! Each bounded machine prefix has a typed public history. The
ordinary log and first-visit book coincide on their domain. Repeated
keys keep their original parser even if the new question differs. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineRun
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open IssueCall FlowSupplyLog WorkNumbers IssueClaim ConcreteTrace
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000

variable {P R D I : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

open OnlineAsk OnlineSeen FlowSupplyReplay

variable (ops : D → Ask l labels stage) (choose : Choose ops) (out : Log ops → List I)
    [Nonempty (K P R)] (X B : Type) (a : ℕ)

abbrev ctrl := machine (driver (OnlineAsk.source ops choose out)) a X B
abbrev Ledger := Book (Cell l labels X B) (State (Log ops))

def Right (s : State (Log ops)) (L : Ledger ops X B) : Prop :=
  (∀ c, noted ops s.2 c → Seen (OnlineAsk.source ops choose out) X B L c) ∧
  (∀ j, L j ≠ none ↔ j ∈ OnlineAsk.keys ops s.2)

theorem fetch {s : State (Log ops)} {j : J P R t}
    (pick : (ctrl ops choose out X B a).pick s = some j) :
    ∃ i, choose s.2 = some i ∧ j = addr (ops i) ∧
      instruction (driver (OnlineAsk.source ops choose out)) a s =
        FlowDraw.erase (send (ops i) (fun x => ⟨i,x⟩ :: s.2)) := by
  change FlowCore.position (instruction _ _ _) = some j at pick
  unfold instruction at pick ⊢
  split at pick
  · rename_i can
    rw [ite_eq_left can]
    change FlowCore.position (FlowDraw.erase ((OnlineAsk.source ops choose out).step s.2)) = some j at pick
    cases sel : choose s.2 with
    | none => simp [OnlineAsk.source,OnlineAsk.next,sel,FlowDraw.erase,FlowCore.position] at pick
    | some i =>
      rw [issue ops out sel,address] at pick
      exact ⟨i,rfl,(Option.some.inj pick).symm,congrArg FlowDraw.erase (issue ops out sel)⟩
  · contradiction

theorem update {i : D} {s : State (Log ops)}
    (op : instruction (driver (OnlineAsk.source ops choose out)) a s =
        FlowDraw.erase (send (ops i) (fun x => ⟨i,x⟩ :: s.2)))
    (y : Cell l labels X B (addr (ops i))) :
    ((ctrl ops choose out X B a).step s (addr (ops i)) y).2 =
      ⟨i,answer X B (ops i) y⟩ :: s.2 := by
  change (FlowCore.update X B s _ y (instruction _ _ _)).2 = _
  rw [op]
  exact respond X B (ops i) _ s y

variable [DecidableEq (K P R)]

theorem step {s : State (Log ops)} {L : Ledger ops X B} {j : J P R t}
    (inv : Right ops choose out X B s L)
    (pick : (ctrl ops choose out X B a).pick s = some j) (y : Cell l labels X B j) :
    Right ops choose out X B ((ctrl ops choose out X B a).step s j y) (record L j s y) := by
  obtain ⟨i,sel,rfl,op⟩ := fetch ops choose out X B a pick
  unfold Right
  rw [update ops choose out X B a op y]
  constructor
  · intro c h
    rcases h with old | ⟨fresh,report⟩
    · exact preserve _ _ _ L (keeps L _ s y) (inv.1 c old)
    · have new : L (addr (ops i)) = none := by
        by_contra ne
        exact fresh ((inv.2 _).mp ne)
      exact observe _ X B _ s (ops i) _ y (written L _ s y new) (issue ops out sel) report
  · intro k
    change _ ↔ k ∈ addr (ops i) :: OnlineAsk.keys ops s.2
    rw [List.mem_cons]
    by_cases same : k = addr (ops i)
    · subst k
      refine iff_of_true ?_ (.inl rfl)
      by_cases new : L (addr (ops i)) = none
      · rw [written L _ s y new]
        exact Option.some_ne_none _
      · rw [revisit L _ s y new]
        exact new
    · rw [or_iff_right same,← inv.2 k]
      simp only [record]
      split
      · rw [Function.update_of_ne same]
      · rfl

theorem invariant (b : ℕ) {n s L}
    (path : Reach (ctrl ops choose out X B a)
      (start (driver (OnlineAsk.source ops choose out)) a b) n s L) :
    Right ops choose out X B s L := by
  induction path with
  | start =>
    constructor
    · intro c h
      exact False.elim h
    · intro j
      exact iff_of_false (fun h => h rfl) (List.not_mem_nil)
  | stop _ _ ih => exact ih
  | miss _ pick _ y ih => exact step ops choose out X B a ih pick y
  | @hit n h L j h₀ y _ pick old ih =>
    have next := step ops choose out X B a ih pick y
    rw [revisit L j h y (by rw [old]; exact Option.some_ne_none _)] at next
    exact next

end CST2.OnlineRun
#print axioms CST2.OnlineRun.fetch
#print axioms CST2.OnlineRun.update
#print axioms CST2.OnlineRun.step
#print axioms CST2.OnlineRun.invariant
