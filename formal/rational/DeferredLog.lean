import DeferredMatch

/-! A completed opening is checked against ordinary public messages and
individual answers. Dependencies are addresses, with no ordering condition
on their arrival in the log. They do not contain earlier random values. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Wire.Deferred
open Compose
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200
set_option exponentiation.threshold 2048
variable {B F K I O C Y : Type} [Field B] [Field K] {k l c : Bool}

variable {A V : I → Type} {spec : Journal.Layout A} [DecidableEq I]

structure Format (V : I → Type) (B F K : Type) [Field B] [Field K] (k l c : Bool) : Type 1 where
  kind : (i : I) → Kind B K k l c (V i)
  body : I → List (Sigma V) → Sheet B F K l c
  parent : I → Stage → I
  coeff : Rounds K 9 → K → Fin 96 → K[X]

variable (v : Visible spec V) (f : Format V B F K k l c)
  (xs : List (Sigma V)) (s : Sheet B F K l c) (keys : Stage → I)

/-- Only the fields selected by 'printed' are used from body. In particular,
the parser need not predict any draw, even that of an unseen parent. -/
def Published : Prop :=
  s.L = f.coeff s.early s.ζ ∧
  ∀ st, let i := keys st
    (f.kind i).tag = some st ∧ (spec.code i).isKey ∧ v.permit xs i st ∧
    (∃ y, Visible.answer i xs = some y ∧ Kind.hit s y (f.kind i)) ∧
    printed s st = printed (f.body i (Visible.before i xs)) st ∧
    ∀ j, number j < number st → keys j = f.parent i j

def finish (b : Book B F K I O C l c) : Book B F K I O C l c :=
  {b with admitted := fun o => b.admitted o ∧ Published v f xs (b.opening o) (b.key o)}

variable {H R : Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (p : Joint.Program A H R)

def log (w : Tape A) := Merkle.tracePrefix (fun i => v.read i (w i)) (Journal.calls p w)

theorem seen (w : Tape A) (h : Published v f (log v p w) s keys) (st : Stage) :
    let i := keys st
    (f.kind i).tag = some st ∧ i ∈ Journal.calls p w ∧ (spec.code i).isKey ∧
      work spec p w i st ∧ Kind.hit s (v.read i (w i)) (f.kind i) := by
  obtain ⟨tag,key,permit,⟨_,found,hit⟩,_⟩ := h.2 st
  obtain ⟨mem,rfl⟩ := (Visible.found_trace _ _ _ _).mp found
  exact ⟨tag,mem,key,((v.permit_iff p w _ st mem).mp permit).1,hit⟩

omit [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] in
theorem immutable (w : Tape A) (i : I) (x : A i) :
    Visible.before i (log v p (branch w i x)) = Visible.before i (log v p w) := by
  simp only [log, Visible.before_trace]
  simp only [← v.project_trace, branch,
    Merkle.trace_update_before p w i x (Or.inl rfl)]

variable (w : Tape A) (i : I) {x y : A i} {s₁ s₂ : Sheet B F K l c}
    {k₁ k₂ : Stage → I}
    (h₁ : Published v f (log v p (branch w i x)) s₁ k₁)
    (h₂ : Published v f (log v p (branch w i y)) s₂ k₂)

include h₁ h₂ in
theorem recover_log (st : Stage) (a : k₁ st = i) (b : k₂ st = i) :
    headerOK s₁ (v.read i x) (Kind.attach s₂ (f.kind i)) := by
  have r := h₁.2 st
  have t := h₂.2 st
  dsimp only at r t
  rw [a,immutable] at r
  rw [b,immutable] at t
  have hx := seen v f s₁ k₁ p _ h₁ st
  dsimp only at hx
  rw [a, show branch w i x i = x from Function.update_self ..] at hx
  refine recover s₁ s₂ f.coeff st (r.2.2.2.2.1.trans t.2.2.2.2.1.symm)
    ?_ h₁.1 h₂.1 _ _ r.1 hx.2.2.2.2
  intro j lt
  have e := (r.2.2.2.2.2 j lt).trans (t.2.2.2.2.2 j lt).symm
  have hj := seen v f s₁ k₁ p _ h₁ j
  have gj := seen v f s₂ k₂ p _ h₂ j
  dsimp only at hj gj
  have ne : k₁ j ≠ i := by
    intro eq
    have jt := hj.1
    rw [eq,r.1] at jt
    exact (ne_of_lt lt) (congrArg number (Option.some.inj jt).symm)
  rw [← e] at gj
  simp only [branch,Function.update_of_ne ne] at hj gj
  exact same_draw s₁ s₂ _ _ j hj.1 hj.2.2.2.2 gj.2.2.2.2

end RationalSwitch.Wire.Deferred
