import OnlineReplay
import OnlineFile

/-! An online interpreter for a family of opening transcripts.
Eligibility at depth j uses only the first j comparisons. Expected
values are removed from the question that is actually asked. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineFamily
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open IssueCall FlowSupplyLog WorkNumbers IssueClaim ConcreteTrace
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000

variable {P R D I : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

open OnlineAsk OnlineReplay

variable (xs : I → List (Line l labels stage))

abbrev Slot := (i : I) × Fin (xs i).length

def cmd (s : Slot xs) := strip ((xs s.1).get s.2)

abbrev Hist := Log (cmd xs)

def fits (h : Hist xs) (i : I) : Prop :=
  ∀ c ∈ (xs i).take h.length, noted (cmd xs) h c

def candidate (h : Hist xs) (s : Slot xs) : Prop :=
  s.2.val = h.length ∧ fits xs h s.1

def select (h : Hist xs) : Option (Slot xs) :=
  if e : ∃ s, candidate xs h s then some e.choose else none

def finished (h : Hist xs) (i : I) := (xs i).length ≤ h.length ∧ fits xs h i

def emit (propose : Hist xs → List I) (h : Hist xs) :=
  (propose h).filter (fun i => decide (finished xs h i))

theorem completed (propose : Hist xs → List I) (h : Hist xs) (i : I) :
    i ∈ emit xs propose h ↔ i ∈ propose h ∧ (xs i).length ≤ h.length ∧
      ∀ c ∈ xs i, noted (cmd xs) h c := by
  simp only [emit,List.mem_filter,decide_eq_true_eq]
  unfold finished fits
  by_cases le : (xs i).length ≤ h.length
  · rw [List.take_of_length_le le]
  · simp [le]

theorem stop (h : Hist xs) : select xs h = none ↔ ¬ ∃ s, candidate xs h s := by
  unfold select
  split <;> simp_all

theorem selected {h : Hist xs} {s : Slot xs} (e : select xs h = some s) :
    candidate xs h s := by
  unfold select at e
  split at e
  · rename_i a
    exact Option.some.inj e ▸ a.choose_spec
  · contradiction

/-- For liveness only. Two alternatives still compatible with one
history must request the same sampler at that history. They need not
have the same expected answer, continuation, or subsequent key. -/
def Causal : Prop :=
  ∀ h : Hist xs, ∀ i j, candidate xs h i → candidate xs h j → cmd xs i = cmd xs j

theorem ask (causal : Causal xs) {h : Hist xs} {i : I} (ok : fits xs h i)
    (more : h.length < (xs i).length) :
    ∃ s, select xs h = some s ∧ cmd xs s = strip ((xs i)[h.length]) := by
  let slot : Slot xs := ⟨i,⟨h.length,more⟩⟩
  have eligible : candidate xs h slot := ⟨rfl,ok⟩
  cases e : select xs h with
  | none => exact ((stop xs h).mp e ⟨slot,eligible⟩).elim
  | some s => exact ⟨s,rfl,causal h _ _ (selected xs e) eligible⟩

theorem advance {h : Hist xs} {i : I} (ok : fits xs h i) (more : h.length < (xs i).length)
    (e : Event (cmd xs)) (fresh : addr (cmd xs e.1) ∉ OnlineAsk.keys (cmd xs) h)
    (reply : reports (cmd xs e.1) e.2 ((xs i)[h.length])) : fits xs (e::h) i := by
  intro c hc
  rw [List.length_cons,List.take_succ_eq_append_getElem more] at hc
  rcases List.mem_append.mp hc with old|new
  · exact .inl (ok c old)
  · obtain rfl := List.mem_singleton.mp new
    exact .inr ⟨fresh,reply⟩

theorem missed (h : Hist xs) (i : I) (c : Line l labels stage)
    (tried : c ∈ (xs i).take h.length) (bad : ¬noted (cmd xs) h c) :
    ¬fits xs h i := fun ok => bad (ok c tried)

end CST2.OnlineFamily
#print axioms CST2.OnlineFamily.completed
#print axioms CST2.OnlineFamily.stop
#print axioms CST2.OnlineFamily.selected
#print axioms CST2.OnlineFamily.ask
#print axioms CST2.OnlineFamily.advance
#print axioms CST2.OnlineFamily.missed
