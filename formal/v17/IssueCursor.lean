import IssueCall
import FlowSupplyReplay

/-! Reading the instruction at the current program counter. The machine
will not issue a request in either stopped state or after a cutoff. -/
open scoped Classical
noncomputable section
namespace CST2.IssueCursor
open IssueCall
open FramedKey JointCodec FlowOwner FlowCore FlowDraw PhaseKeys GateReceipt
open FlowSupplyLog WorkNumbers IssueClaim
set_option maxHeartbeats 3600000
set_option maxRecDepth 18400

variable {P R : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}

variable [Nonempty (K P R)] [DecidableEq (K P R)]
    (xs : List (Line l labels stage)) (X B : Type)

abbrev memory := Book (Cell l labels X B) (State PC)
abbrev ctrl (a : ℕ) := machine (driver (source xs)) a X B

def Seen (L : memory (l:=l) (labels:=labels) X B) (c : Line l labels stage) : Prop :=
  ∃ s y, L (key c) = some (s,y) ∧ Good X B c y ∧
    ∃ n, (source xs).step s.2 = command n c

def Correct (s : State PC) (L : memory (l:=l) (labels:=labels) X B) : Prop :=
  ∀ i, s.2 = some i →
    (∀ c ∈ xs.take i, Seen xs X B L c) ∧
    (∀ k, L k ≠ none → k ∈ (xs.take i).map key)

variable (a : ℕ) {s : State PC} {j : J P R t}

omit [DecidableEq (K P R)] in
theorem initial (b : ℕ) :
    Correct xs X B (start (driver (source xs)) a b) (empty _ _) := by
  intro i eq
  change some 0 = some i at eq
  cases Option.some.inj eq
  simp [empty]

omit [DecidableEq (K P R)] in
theorem fetch (pick : (ctrl xs X B a).pick s = some j) :
    ∃ i c, s.2 = some i ∧ xs[i]? = some c ∧ j = key c ∧
      instruction (driver (source xs)) a s = FlowDraw.erase (command (i+1) c) := by
  change FlowCore.position (instruction _ _ _) = some j at pick
  unfold instruction at pick ⊢
  split at pick
  · rename_i can
    rw [ite_eq_left can]
    change FlowCore.position (FlowDraw.erase ((source xs).step s.2)) = some j at pick
    cases eq : s.2 with
    | none => simp [eq,source,FlowDraw.erase,FlowCore.position] at pick
    | some i =>
      cases get : xs[i]? with
      | none => simp [eq,source,get,FlowDraw.erase,FlowCore.position] at pick
      | some c =>
        rw [eq,IssueCall.advance xs i get,IssueCall.position] at pick
        exact ⟨i,c,rfl,get,(Option.some.inj pick).symm,by
          change FlowDraw.erase ((source xs).step (some i)) = _
          rw [IssueCall.advance xs i get]⟩
  · contradiction

omit [Nonempty (K P R)] [DecidableEq (K P R)] in
theorem prefix_at {i : ℕ} {c : Line l labels stage} (get : xs[i]? = some c) :
    xs.take (i+1) = xs.take i ++ [c] := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp get
  exact List.take_succ_eq_append_getElem lt

omit [Nonempty (K P R)] [DecidableEq (K P R)] in
theorem new_key (uniq : (xs.map key).Nodup) {i : ℕ} {c : Line l labels stage}
    (get : xs[i]? = some c) : key c ∉ (xs.take i).map key := by
  have nd := uniq.sublist (List.Sublist.map key (List.take_sublist (i+1) xs))
  rw [prefix_at xs get,List.map_append,List.map_singleton,List.nodup_append] at nd
  intro old
  exact nd.2.2 _ old _ (List.mem_singleton_self _) rfl

end CST2.IssueCursor
#print axioms CST2.IssueCursor.initial
#print axioms CST2.IssueCursor.fetch
#print axioms CST2.IssueCursor.prefix_at
#print axioms CST2.IssueCursor.new_key
