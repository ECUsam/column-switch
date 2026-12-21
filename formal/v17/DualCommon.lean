import DualDocket

/-! The witness set and raw message depend on a single registration.
Quantification is over all positions of the output list, including
duplicates and arbitrarily many accepting openings of the commitment. -/
open scoped Classical
noncomputable section
namespace CST2.DualCommon
open DualRegister DualJournal DualPacket DualDocket
open CST2.Bind (MatrixMap)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p t : ℕ} [CharP F p] {c : Config Spec F K p}
  {j : Journal Spec} {h : Streams K} (b : Batch c j t)

theorem same (e f : Entry c j h t) (eq : e.ref = f.ref)
    (a : e.item.success) (d : f.item.success) :
    e.item.extract = f.item.extract := by
  rcases e with ⟨u,x,i⟩
  rcases f with ⟨u',y,k⟩
  change u = u' at eq
  subst u'
  exact (repeated x y a d).1

def Consistent (e : Entry c j b.draws t) (X : MatrixMap F 5 14) :=
  (parent c j b.draws e.ref).W X ∧
  ∀ f ∈ b.entries, e.ref = f.ref → Checks f.item →
    f.item.extract = some X ∧ f.item.read X = f.item.reply.answer

/-- One output matrix simultaneously answers every accepted query at
the same commitment. The reference entry itself rules out ambiguity. -/
theorem unique_message (clean : ¬b.bad) (e : Entry c j b.draws t)
    (he : e ∈ b.entries) (ha : Checks e.item) :
    ∃! X, Consistent b e X := by
  have all : ∀ z ∈ b.entries, Checks z.item → z.item.success :=
    fun z hz ok => of_not_not fun bad => clean ⟨z,hz,ok,bad⟩
  have a := all e he ha
  obtain ⟨X,hx,hw,unique,_⟩ := a
  refine ⟨X,⟨hw,?_⟩,fun _ z => unique _ z.1⟩
  intro f hf eq ok
  have q := all f hf ok
  have sameOut := (same e f eq (all e he ha) q).symm.trans hx
  obtain ⟨Y,hy,_,_,val⟩ := q
  have hyx := Option.some.inj (hy.symm.trans sameOut)
  exact ⟨sameOut,hyx ▸ val⟩

theorem complete (clean : ¬b.bad) (e : Entry c j b.draws t)
    (he : e ∈ b.entries) (ha : Checks e.item) :
    ∃ X, Consistent b e X ∧ e.item.extract = some X ∧ e.item.read X = e.item.reply.answer := by
  obtain ⟨X,hX,_⟩ := unique_message b clean e he ha
  exact ⟨X,hX,hX.2 e he rfl ha⟩

end CST2.DualCommon
