import PhaseDeskTime

/-! Ordered receipt log. An entry remembers both the machine state
before the first visit and the actual answer. Repeated queries never
replace their entry. No terminal time is built into this fold. -/
open scoped Classical
noncomputable section
namespace CST2.FlowSupplyLog
open FreshOrder GateOrder GatePath
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800

variable {J H : Type} {Y : J → Type}

abbrev Book (Y : J → Type) (H : Type) := ∀ k, Option (H × Y k)

def empty (Y : J → Type) (H : Type) : Book Y H := fun _ => none

def Keeps (L L' : Book Y H) : Prop :=
  ∀ k h y, L k = some (h,y) → L' k = some (h,y)

variable [DecidableEq J]

def record (L : Book Y H) (k : J) (h : H) (y : Y k) : Book Y H :=
  if L k = none then Function.update L k (some (h,y)) else L

theorem keeps (L : Book Y H) (k : J) (h : H) (y : Y k) :
    Keeps L (record L k h y) := by
  intro j a b he
  unfold record
  split
  · rename_i hn
    have ne : j ≠ k := by
      intro eq
      subst j
      rw [he] at hn
      contradiction
    rw [Function.update_of_ne ne,he]
  · exact he

theorem revisit (L : Book Y H) (k : J) (h : H) (y : Y k)
    (old : L k ≠ none) : record L k h y = L := by
  rw [record,ite_eq_right old]

theorem written (L : Book Y H) (k : J) (h : H) (y : Y k) (new : L k = none) :
    record L k h y k = some (h,y) := by
  rw [record,ite_eq_left new,Function.update_self]

variable (M : Machine Y H) (s : H) (w : ∀ k, Y k)

def book : ℕ → Book Y H
  | 0 => empty Y H
  | n+1 =>
    let h := state M w n s
    match M.pick h with
    | none => book n
    | some k => record (book n) k h (w k)

theorem step (n : ℕ) (k : J) :
    book M s w (n+1) k =
      if book M s w n k = none ∧ M.pick (state M w n s) = some k then
        some (state M w n s,w k) else book M s w n k := by
  rw [book]
  cases he : M.pick (state M w n s) with
  | none => simp
  | some j =>
    by_cases eq : k = j
    · subst j
      by_cases hz : book M s w n k = none <;> simp [record,hz]
    · simp only [record,Option.some.injEq,Ne.symm eq,and_false,ite_false]
      split
      · exact Function.update_of_ne eq _ _
      · rfl

theorem later {n t : ℕ} (le : n ≤ t) : Keeps (book M s w n) (book M s w t) := by
  induction le with
  | refl => exact fun _ _ _ h => h
  | step _ ih =>
    intro k h y eq
    have e := ih k h y eq
    rw [step,e]
    simp

theorem absent_iff (n : ℕ) (k : J) :
    book M s w n k = none ↔ k ∉ keys M w n s := by
  induction n with
  | zero => simp [book,empty,keys]
  | succ n ih =>
    rw [step,seen]
    unfold fresh
    by_cases e : book M s w n k = none
    · simp [e,ih.mp e]
    · have hk := not_not.mp (mt ih.mpr e)
      simp [e,hk]

theorem visit {n : ℕ} {k : J} {h : H} {y : Y k}
    (he : book M s w n k = some (h,y)) :
    ∃ i < n, fresh M s w i k ∧ h = state M w i s ∧ y = w k := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [step] at he
    split at he
    · rename_i hs
      have e := Prod.mk.inj (Option.some.inj he)
      exact ⟨n,Nat.lt_succ_self _,⟨hs.2,(absent_iff M s w n k).mp hs.1⟩,e.1.symm,e.2.symm⟩
    · obtain ⟨i,hi,hf⟩ := ih he
      exact ⟨i,Nat.lt_succ_of_lt hi,hf⟩

theorem stored {n : ℕ} {k : J} (pick : M.pick (state M w n s) = some k) :
    book M s w (n+1) = record (book M s w n) k (state M w n s) (w k) := by
  simp only [book,pick]

omit [DecidableEq J] in
theorem advance (n : ℕ) :
    state M w (n+1) s =
      match M.pick (state M w n s) with
      | none => state M w n s
      | some k => M.step (state M w n s) k (w k) := by
  induction n generalizing s with
  | zero =>
    cases he : M.pick s <;> simp [state,he]
  | succ n ih =>
    cases he : M.pick s with
    | none => simp [state,he]
    | some j => simpa only [state,he] using ih (M.step s j (w j))

end CST2.FlowSupplyLog
#print axioms CST2.FlowSupplyLog.keeps
#print axioms CST2.FlowSupplyLog.revisit
#print axioms CST2.FlowSupplyLog.written
#print axioms CST2.FlowSupplyLog.step
#print axioms CST2.FlowSupplyLog.later
#print axioms CST2.FlowSupplyLog.absent_iff
#print axioms CST2.FlowSupplyLog.visit
#print axioms CST2.FlowSupplyLog.stored
#print axioms CST2.FlowSupplyLog.advance
