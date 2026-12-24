import RequestRounds
import CheckedScreen

/-! A public request contains the messages and draws available by this
stage. A sheet is convenient storage for a prefix. Its remaining entries
are ignored. The admission test never evaluates the rational solver or
the reference state of the sumcheck. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600

variable {B F K Y : Type} [Field B] [Field K] {k l c : Bool}

inductive Frame (B F K : Type) [Field B] [Field K] (k l c : Bool) (Y : Type) : Type 1
  | unused
  | anchor {Z : Type} [Fintype Z] (view : Y ≃ Pair K × Z) (page : Page F l)
  | projection {Z : Type} [Fintype Z] (view : Y ≃ Sample K × Z) (page : Page F l) (a : Form K)
  | multiplier {Z : Type} [Fintype Z] (view : Y ≃ Z × Draws B c) (page : TailPage B c)
  | head {Z : Type} [Fintype Z] (view : Y ≃ Z × Test l × Weight K l) (p : Sheet B F K l c)
  | tail {Z : Type} [Fintype Z] (view : Y ≃ Z × Back c) (p : Sheet B F K l c)
  | link {Z : Type} [Fintype Z] (view : Y ≃ Z × Point k K) (p : Sheet B F K l c)
  | first {Z : Type} [Fintype Z] (j : Fin 9) (view : Y ≃ Z × K) (p : Sheet B F K l c)
  | last {Z : Type} [Fintype Z] (j : Fin 5) (view : Y ≃ Z × K) (p : Sheet B F K l c)

def headerOK (s : Sheet B F K l c) (y : Y) : Frame B F K k l c Y → Prop
  | .unused => False
  | @Frame.anchor _ _ _ _ _ _ _ _ _ _ _ v p => s.page = p ∧ s.form.z = (v y).1
  | @Frame.projection _ _ _ _ _ _ _ _ _ _ _ v p a =>
    s.page = p ∧ s.form = a ∧ s.sample = (v y).1
  | @Frame.multiplier _ _ _ _ _ _ _ _ _ _ _ v p =>
    s.first.page = p ∧ s.first.coins = (v y).2
  | @Frame.head _ _ _ _ _ _ _ _ _ _ _ v p =>
    s.page = p.page ∧ s.form = p.form ∧ s.sample = p.sample ∧ s.first = p.first ∧
    s.draw = (v y).2.1 ∧ s.η = (v y).2.2
  | @Frame.tail _ _ _ _ _ _ _ _ _ _ _ v p =>
    s.first = p.first ∧ s.early = p.early ∧ s.h = p.h ∧ s.ζ = p.ζ ∧
    s.L = p.L ∧ s.g = p.g ∧ s.lateDraw = (v y).2
  | @Frame.link _ _ _ _ _ _ _ _ _ _ _ v p =>
    s.first = p.first ∧ s.early = p.early ∧ s.h = p.h ∧ s.ζ = (v y).2.val
  | @Frame.first _ _ _ _ _ _ _ _ _ _ _ j v p =>
    SameStart s p ∧ Prior s.early p.early j ∧ (s.early j).z = (v y).2
  | @Frame.last _ _ _ _ _ _ _ _ _ _ _ j v p =>
    SameStart s p ∧ s.early = p.early ∧ s.h = p.h ∧
    Prior s.late p.late j ∧ (s.late j).z = (v y).2

variable [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Layout K)

/-- This map constructs the analytical data used by the proof. -/
def slotOf : Frame B F K k l c Y → Slot B F K k l c Y
  | .unused => .unused
  | @Frame.anchor _ _ _ _ _ _ _ _ _ _ _ v p => .anchor v p
  | @Frame.projection _ _ _ _ _ _ _ _ _ _ _ v p a => .projection v p a
  | @Frame.multiplier _ _ _ _ _ _ _ _ _ _ _ v p => .multiplier v p
  | @Frame.head _ _ _ _ _ _ _ _ _ _ _ v p => .head v p
  | @Frame.tail _ _ _ _ _ _ _ _ _ _ _ v p => .tail v (second e p)
  | @Frame.link _ _ _ _ _ _ _ _ _ _ _ v p => .link v (before e p)
  | @Frame.first _ _ _ _ _ _ _ _ _ _ _ j v p => .first j v (packet (initial d e p) p.early j)
  | @Frame.last _ _ _ _ _ _ _ _ _ _ _ j v p => .last j v (packet (finalState d e p) p.late j)

theorem checked_header (s : Sheet B F K l c) (y : Y) (f : Frame B F K k l c Y)
    (h : headerOK s y f) : agree d e s y (slotOf d e f) := by
  have hb (p : Sheet B F K l c) (hf : s.first = p.first) (hu : s.early = p.early)
      (hh : s.h = p.h) : before e s = before e p := by
    unfold before
    congr 1
  cases f with
  | unused | anchor | projection | multiplier | head => exact h
  | tail v p =>
    obtain ⟨hf,hu,hh,hz,hl,hg,hd⟩ := h
    refine ⟨?_,hd⟩
    rw [second, second, hb p hf hu hh,hz,hl,hg]
  | link v p =>
    obtain ⟨hf,hu,hh,hz⟩ := h
    exact ⟨hb p hf hu hh,hz⟩
  | first j v p =>
    obtain ⟨hs,hp,hz⟩ := h
    refine ⟨?_,hz⟩
    rw [same_initial d e s p hs, prior_packet _ _ _ _ hp]
  | last j v p =>
    obtain ⟨hs,hu,hh,hp,hz⟩ := h
    refine ⟨?_,hz⟩
    rw [same_final d e s p hs hu hh, prior_packet _ _ _ _ hp]

end RationalSwitch.Wire
