import TreeProgram

/-! A pullback on the non-tree coordinates leaves the ordered tree
transcript, registration times and source tags unchanged. -/
open scoped Classical
noncomputable section
namespace CST2.JointPlan
open TreeProgram TreeFreeze
set_option maxHeartbeats 2300000

variable {X X' H S B D : Type} {t : ℕ}
    (P : Plan X H S B D t) (f : X' → X)

def adapt : Plan X' H S B D t where
  init := P.init ∘ f
  ask := P.ask
  next := P.next
  emit := P.emit

theorem state_eq (k : ℕ) (x : X') (y : Fin k → D) :
    state (adapt P f) k (x,y) = state P k (f x,y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,state]
    simp only [ih]
    rfl

variable (w : TreeMachine.Tape X' D t)

theorem query_eq (k : ℕ) :
    query (adapt P f) k (TreeMachine.past w k) =
      query P k (TreeMachine.past ((f w.1.1,w.1.2),w.2) k) := by
  unfold query TreeMachine.past
  rw [state_eq]
  rfl

theorem batch_eq (k : ℕ) :
    batch (adapt P f) k (TreeMachine.past w k) =
      batch P k (TreeMachine.past ((f w.1.1,w.1.2),w.2) k) := by
  unfold batch TreeMachine.past
  rw [state_eq]
  rfl

theorem count_eq :
    count (adapt P f) w = count P ((f w.1.1,w.1.2),w.2) := by
  apply le_antisymm
  · apply Nat.find_min'
    have h := Nat.find_spec (exists_limit P ((f w.1.1,w.1.2),w.2))
    unfold limit at *
    rwa [query_eq]
  · apply Nat.find_min'
    have h := Nat.find_spec (exists_limit (adapt P f) w)
    unfold limit at *
    rwa [query_eq] at h

theorem entry (k : ℕ) (h : k < count (adapt P f) w)
    (h' : k < count P ((f w.1.1,w.1.2),w.2)) :
    TreeMachine.lines (machine (adapt P f)) w ⟨k,h⟩ =
    TreeMachine.lines (machine P) ((f w.1.1,w.1.2),w.2) ⟨k,h'⟩ := by
  have get {a b : Option (Address S × B)} (e : a = b) (ha : a.isSome) (hb : b.isSome) :
      a.get ha = b.get hb := by subst b; rfl
  have hk := lt_of_lt_of_le h (cap _ _)
  have eq := get (query_eq P f w k)
    ((active (adapt P f) w k hk).mp h)
    ((active P ((f w.1.1,w.1.2),w.2) k hk).mp h')
  exact congrArg (fun p : Address S × B => (⟨p.1,p.2,w.1.2 ⟨k,hk⟩⟩ : Entry S B D)) eq

theorem rows :
    List.ofFn (TreeMachine.lines (machine (adapt P f)) w) =
    List.ofFn (TreeMachine.lines (machine P) ((f w.1.1,w.1.2),w.2)) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_ofFn]
    exact count_eq P f w
  · intro k hk hk'
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact entry P f w k _ _

theorem registrations :
    TreeMachine.rows (machine (adapt P f)) w =
    TreeMachine.rows (machine P) ((f w.1.1,w.1.2),w.2) := by
  simp only [TreeMachine.rows,machine,count_eq,batch_eq]

theorem labels :
    tags (adapt P f) w = tags P ((f w.1.1,w.1.2),w.2) := by
  simp only [tags,count_eq,batch_eq]

end CST2.JointPlan
#print axioms CST2.JointPlan.state_eq
#print axioms CST2.JointPlan.query_eq
#print axioms CST2.JointPlan.batch_eq
#print axioms CST2.JointPlan.count_eq
#print axioms CST2.JointPlan.entry
#print axioms CST2.JointPlan.rows
#print axioms CST2.JointPlan.registrations
#print axioms CST2.JointPlan.labels
