import FlowEmitPath

/-! The terminal constructor is reversible on raw data. Lookups are
unconditional, use the actual challenge at each position, and update both
vectors before the next lookup. The scalar is recovered from the raw wire
equation. Erasure preserves the initial scalar and every packet field. -/
open scoped Classical
noncomputable section
namespace CST2.IssueEnd
open FlowNeedBase ReverseEnd ReverseBatch HonestEnd HonestRun Tensor ProtocolPath
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

variable {J E : Type} [Field E] [Fintype E] {Q : Supply J}

/-- One lookup for each ordinary wire packet, even after a failed local test. -/
def rounds (Q : Supply J) : (k : ℕ) → Vec E k → Vec E k → List (Packet E) → Prop
  | 0, _, _, [] => True
  | k+1, x, y, p::ps =>
    (∃ j, Q j (accident x y p.g) p.challenge) ∧
      rounds Q k (fold p.challenge x) (fold p.challenge y) ps
  | _, _, _, _ => False

variable {Y : Type} {n T : ℕ} {a : State E Y n}

/-- The Path.last constructor already enforces the scalar equation. -/
def Slots (Q : Supply J) : Path E a T 0 → Prop
  | .last b d x w η _ t fs _ =>
    (∃ j, Q j (miss b T x) d) ∧
    (∃ j, Q j (cancel b x d) η) ∧ ordinary _ t fs ∧ rounds Q _ x w fs

theorem assemble {k : ℕ} {x y : Vec E k} {t : Word E k} {fs : List (Packet E)}
    (shape : ordinary k t fs) (look : rounds Q k x y fs) :
    Nonempty (FlowEmitEnd.Folds Q E x y t fs) := by
  induction k generalizing fs with
  | zero =>
    cases fs with
    | cons => exact False.elim shape
    | nil =>
      have eq : t = () := Subsingleton.elim (α := Unit) _ _
      subst t
      exact ⟨.nil x y⟩
  | succ k ih =>
    cases fs with
    | nil => exact False.elim shape
    | cons p ps =>
      change E × Word E k at t
      obtain ⟨r,t⟩ := t
      obtain ⟨q,i,e,g,c⟩ := p
      change q = false ∧ i = 0 ∧ c = r ∧ ordinary k t ps at shape
      obtain ⟨rfl,rfl,rfl,shape⟩ := shape
      rw [rounds] at look
      obtain ⟨⟨j,hj⟩,more⟩ := look
      obtain ⟨tail⟩ := ih shape more
      exact ⟨.cons x y g e ⟨j,_,hj⟩ tail⟩

theorem build {p : Path E a T 0} (h : Slots Q p) :
    ∃ q : FlowEmitPath.Built Q E a T 0, FlowEmitPath.erase q = p := by
  cases p with
  | last b d x w η ν t fs wire =>
    rw [Slots] at h
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,shape,look⟩ := h
    obtain ⟨folds⟩ := assemble shape look
    have eq : ν = HonestBatch.dot w x - total a x d η := by rw [wire,sub_sub_cancel]
    subst ν
    exact ⟨.last ⟨_,x,w,⟨i,d,hi⟩,⟨j,η,hj⟩,t,fs,folds⟩,rfl⟩

theorem rounds_mono {Q' : Supply J} {k : ℕ} {x y : Vec E k} {fs : List (Packet E)}
    (ext : Extends Q Q') (h : rounds Q k x y fs) : rounds Q' k x y fs := by
  induction k generalizing fs with
  | zero => cases fs <;> exact h
  | succ k ih =>
    cases fs with
    | nil => exact False.elim h
    | cons p ps =>
      rw [rounds] at h ⊢
      obtain ⟨⟨j,hj⟩,more⟩ := h
      exact ⟨⟨j,ext j _ _ hj⟩,ih more⟩

theorem extend {Q' : Supply J} {p : Path E a T 0}
    (ext : Extends Q Q') (h : Slots Q p) : Slots Q' p := by
  cases p with
  | last =>
    rw [Slots] at h ⊢
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,shape,look⟩ := h
    exact ⟨⟨i,ext i _ _ hi⟩,⟨j,ext j _ _ hj⟩,shape,rounds_mono ext look⟩

end CST2.IssueEnd
#print axioms CST2.IssueEnd.assemble
#print axioms CST2.IssueEnd.build
#print axioms CST2.IssueEnd.rounds_mono
#print axioms CST2.IssueEnd.extend
