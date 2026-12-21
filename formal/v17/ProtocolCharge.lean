import LiveCharge
import PathOpening

/-! Route failures in protocol order, then locate the first query of
the chosen key in log order. A watch on a switch may trigger before
the corresponding raw fault. A later fee is never needed after a hit. -/
open scoped Classical
noncomputable section
namespace CST2.ProtocolCharge
open PathOpening PathEvents DrawLaw LiveCharge
set_option maxHeartbeats 1200000

/-- A block is one scalar test or six raw tests sharing five distinct
challenge positions. The latter has a common prefix potential. -/
inductive Block (t : ℕ) : List Prop → Type 1 where
  | one (p : Prop) (slot : Fin t) : Block t [p]
  | switch {Z B E : Type} [Fintype Z] [Fintype B] [Fintype E]
      (A : ℕ → Tape Z B E → Prop) (lock sample cancel : Tape Z B E → Prop)
      (fold : ℕ → Tape Z B E → Prop) (bounds : ℕ → ℚ)
      (prefixes : Adaptive.PrefixBounds (hist Z B E) A bounds)
      (w : Tape Z B E) (slot : Fin 5 ↪ Fin t) :
      Block t [lock w, sample w, cancel w, fold 1 w, fold 2 w, fold 3 w]

variable {t : ℕ} {xs : List Prop}

def trigger : {xs : List Prop} → Block t xs → Fin t → Prop
  | _, .one p u, i => u = i ∧ p
  | _, @Block.switch _ _ _ _ _ _ _ A l s c f _ _ w slot, i =>
      ∃ j, slot j = i ∧ enabled A l s c f w j

theorem exists_trigger (b : Block t xs) (h : hit xs) : ∃ i, trigger b i := by
  cases b with
  | one p u =>
    simp only [PathEvents.cons,PathEvents.empty,or_false] at h
    exact ⟨u,rfl,h⟩
  | switch A l s c f p hb w slot =>
    simp only [PathEvents.cons,PathEvents.empty,or_false] at h
    obtain ⟨j,hj⟩ := LiveCharge.five A l s c f hb w h
    exact ⟨slot j,j,rfl,hj⟩

inductive Route (t : ℕ) : List Prop → Type 1 where
  | done : Route t []
  | push {as' bs : List Prop} (b : Block t as') (rest : Route t bs) : Route t (as' ++ bs)

def first : {xs : List Prop} → Route t xs → Fin t → Prop
  | _, .done, _ => False
  | _, .push b r, i => trigger b i ∨ ((∀ j, ¬trigger b j) ∧ first r i)

theorem exhaust (r : Route t xs) (h : hit xs) : ∃ i, first r i := by
  induction r with
  | done => exact (PathEvents.empty h).elim
  | @push as' bs b rest ih =>
    by_cases a : ∃ i, trigger b i
    · obtain ⟨i,hi⟩ := a
      exact ⟨i,.inl hi⟩
    obtain ⟨p,hp,he⟩ := h
    rcases List.mem_append.mp hp with hp | hp
    · exact (a (exists_trigger b ⟨p,hp,he⟩)).elim
    obtain ⟨i,hi⟩ := ih ⟨p,hp,he⟩
    exact ⟨i,.inr ⟨fun j hj => a ⟨j,hj⟩,hi⟩⟩

variable {F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype C] {a b : ℕ}

theorem locate (o : Transcript F K C a b) (r : Route t (entries o))
    (hs : setupOK o) (ha : (opening o).accept) (hb : ¬success o) :
    ∃ i, first r i := by
  apply exhaust
  by_contra h
  exact hb (deterministic o hs ha h)

end CST2.ProtocolCharge
#print axioms CST2.ProtocolCharge.exists_trigger
#print axioms CST2.ProtocolCharge.exhaust
#print axioms CST2.ProtocolCharge.locate
