import FuelTreeStamp
import JointPlan

/-! A bounded tree wrapper. Calls consume the read quota. Emitted
values use an independent quota, counting also the terminal batch.
The counter counts all requested values, even after saturation. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FuelTree
open TreeProgram TreeMachine TreeSpent FuelTreeStamp
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

structure State (H : Type) where
  base : H
  calls : ℕ
  requested : ℕ

variable {X X' H S B D : Type} {t : ℕ} (P : Plan X H S B D t) (a b : ℕ)

def plan : Plan X (State H) S B D t where
  init x := ⟨P.init x,0,0⟩
  ask h := if h.calls < a then P.ask h.base else none
  next h d := ⟨P.next h.base d,h.calls+1,h.requested+(P.emit h.base).length⟩
  emit h := stamp h.requested ((P.emit h.base).take (b-h.requested))

def used (h : State H) : Finset (Fin t ⊕ ℕ) :=
  (∅ : Finset (Fin t)).disjSum (range (min b h.requested))

theorem at_mark (h : State H) (i : Fin t ⊕ ℕ) :
    i ∈ marks (plan P a b) h ↔
      ∃ j, i = Sum.inr j ∧ h.requested ≤ j ∧ j < b ∧
        j < h.requested+(P.emit h.base).length := by
  change i ∈ (stamp h.requested ((P.emit h.base).take (b-h.requested))).map Prod.fst ↔ _
  rw [mark,List.length_take]
  apply exists_congr
  intro j
  exact and_congr_right fun _ => by omega

theorem next_used (h : State H) (d : D) :
    used (t:=t) b ((plan P a b).next h d) =
      used b h ∪ (marks (plan P a b) h).toFinset := by
  ext i
  rw [mem_union,List.mem_toFinset,at_mark]
  cases i with
  | inl i => simp [used]
  | inr i =>
    simp only [used,inr_mem_disjSum,mem_range,Sum.inr.injEq]
    change i < min b (h.requested + (P.emit h.base).length) ↔ _
    constructor
    · intro hlt
      by_cases lo : i < h.requested
      · exact Or.inl (by omega)
      · exact Or.inr ⟨i,rfl,by omega,by omega,by omega⟩
    · rintro (old | ⟨j,eq,lo,hi,top⟩) <;> omega

def book : Book (plan P a b) where
  spent := used b
  once h := unique _ _
  fresh h i hi := by
    obtain ⟨j,rfl,lo,_⟩ := (at_mark P a b h i).mp hi
    intro old
    have lt := mem_range.mp (inr_mem_disjSum.mp old)
    omega
  keep h d _ := by rw [next_used P a b h d]

theorem closed (w : Tape X D t) (keys : Finset (Fin t)) :
    Closed (plan P a b) (book P a b) w keys b := by
  intro h _ i hi
  rcases mem_union.mp hi with old | new
  · cases i with
    | inl i => simp [book,used] at old
    | inr i =>
      have hlt := mem_range.mp (inr_mem_disjSum.mp old)
      exact inr_mem_disjSum.mpr (mem_range.mpr (by omega))
  · obtain ⟨j,rfl,_,lt,_⟩ := (at_mark P a b h i).mp (List.mem_toFinset.mp new)
    exact inr_mem_disjSum.mpr (mem_range.mpr lt)

variable (w : Tape X D t)

def requested (k : ℕ) := (prior P w k).length

theorem requested_step (k : ℕ) : requested P w (k+1) =
    requested P w k + (batch P k (past w k)).length := by
  simp only [requested,prior_step,List.length_append,List.length_map]

theorem simulate (k : ℕ) (hk : k ≤ a) :
    state (plan P a b) k (past w k) =
    (state P k (past w k)).map (fun h => (⟨h,k,requested P w k⟩ : State H)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ka : k < a := hk
    rw [advance,advance,ih ka.le,requested_step]
    cases hs : state P k (past w k) with
    | none => simp [query,ih ka.le,hs]
    | some h =>
      simp only [query,ih ka.le,hs]
      by_cases ask : (P.ask h).isSome
      · simp [batch,hs,plan,ka,ask]
      · simp [plan,ka,ask]

theorem same_query (k : ℕ) (hk : k < a) :
    query (plan P a b) k (past w k) = query P k (past w k) := by
  unfold query
  rw [simulate P a b w k hk.le]
  cases state P k (past w k) <;> simp [plan,hk]

theorem cutoff : query (plan P a b) a (past w a) = none := by
  unfold query
  rw [simulate P a b w a le_rfl]
  cases state P a (past w a) <;> simp [plan]

theorem cap : count (plan P a b) w ≤ a := by
  apply Nat.find_min'
  exact Or.inr (by rw [cutoff]; simp)

variable (f : X' → X)

def adaptBook : Book (JointPlan.adapt (plan P a b) f) := book (JointPlan.adapt P f) a b

theorem adaptClosed (v : Tape X' D t) (keys : Finset (Fin t)) :
    Closed (JointPlan.adapt (plan P a b) f) (adaptBook P a b f) v keys b :=
  closed (JointPlan.adapt P f) a b v keys

theorem adaptCap (v : Tape X' D t) :
    count (JointPlan.adapt (plan P a b) f) v ≤ a :=
  cap (JointPlan.adapt P f) a b v

end CST2.FuelTree
#print axioms CST2.FuelTree.at_mark
#print axioms CST2.FuelTree.next_used
#print axioms CST2.FuelTree.closed
#print axioms CST2.FuelTree.requested_step
#print axioms CST2.FuelTree.simulate
#print axioms CST2.FuelTree.same_query
#print axioms CST2.FuelTree.cutoff
#print axioms CST2.FuelTree.cap
#print axioms CST2.FuelTree.adaptClosed
#print axioms CST2.FuelTree.adaptCap
