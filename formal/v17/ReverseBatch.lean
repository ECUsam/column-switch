import FiveKeys
import Mathlib.Tactic.Ring

/-! B.1. A selected parent is fixed before the sample. All occurrences
are retained, even when two positions have the same address. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ReverseBatch
open BatchLaw DrawLaw
set_option maxHeartbeats 1100000

structure State (E Y : Type) (n : ℕ) where
  present : Finset (Fin n)
  delta : Y → E
  residual : Y → Fin n → E

variable {E Y Z I X : Type} [Field E] {n s : ℕ} (a : State E Y n)

def support (y : Y) := a.present.filter fun i => a.residual y i = 0
def valid (T : ℕ) (y : Y) := T ≤ (support a y).card ∧ a.delta y = 0

variable (π : (Fin 27 ⊕ Unit ⊕ I) ≃ Fin s) (shift : Z → Fin 27 → E)

def data (sel : Z → Y) : Data E Z I n s where
  G z := support a (sel z)
  e z _ := a.delta (sel z)
  z z _ := shift z
  v z d j := a.residual (sel z) (d (π (.inl j)))
  a z d := a.residual (sel z) (d (π (.inr (.inl ()))))
  u z d i := a.residual (sel z) (d (π (.inr (.inr i))))

variable [Fintype I]

def error (y : Y) (z : Z) (b : Batch E I n s) :=
  Batch28.error (a.delta y) (shift z)
    (fun j => a.residual y (b.1 (π (.inl j))))
    (a.residual y (b.1 (π (.inr (.inl ())))))
    (fun i => a.residual y (b.1 (π (.inr (.inr i))))) b.2

theorem undo (sel : Z → Y) (T : ℕ) (w : Tape Z (Batch E I n s) E)
    (hp : ∀ i, w.2.1.1 i ∈ a.present)
    (hs : ¬sample (data a π shift sel) T w)
    (hc : ¬cancel (data a π shift sel) w)
    (he : error a π shift (sel w.1) w.1 w.2.1 = 0) :
    valid a T (sel w.1) := by
  let d := data a π shift sel
  have h : ¬(d.e w.1 w.2.1.1 ≠ 0 ∨ d.v w.1 w.2.1.1 ≠ 0 ∨
      d.a w.1 w.2.1.1 ≠ 0 ∨ d.u w.1 w.2.1.1 ≠ 0) := fun h => hc ⟨h,he⟩
  obtain ⟨h₀,hv,ha,hu⟩ := (show d.e w.1 w.2.1.1 = 0 ∧ d.v w.1 w.2.1.1 = 0 ∧
      d.a w.1 w.2.1.1 = 0 ∧ d.u w.1 w.2.1.1 = 0 by simpa only [not_or,not_not] using h)
  refine ⟨le_of_not_gt fun hlt => hs ⟨hlt,?_⟩, h₀⟩
  intro i
  refine mem_filter.mpr ⟨hp i,?_⟩
  obtain ⟨j,rfl⟩ := π.surjective i
  rcases j with j | (u|i)
  · exact congrFun hv j
  · cases u
    exact ha
  · exact congrFun hu i

/-- Selection is used solely to define the charged event. The reverse
algorithm never enumerates this frozen set. -/
def pick [Nonempty X] (S : Finset X) (key : Z → X → E) (c : Z → E) (z : Z) : X :=
  if h : ∃ x ∈ S, key z x = c z then h.choose else Classical.arbitrary X

omit [Field E] in
theorem unique [Nonempty X] (S : Finset X) (key : Z → X → E) (c : Z → E)
    (z : Z) (hk : ¬∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ key z x = key z y)
    (x : X) (hx : x ∈ S) (he : key z x = c z) :
    pick S key c z = x := by
  have h : ∃ u ∈ S, key z u = c z := ⟨x,hx,he⟩
  rw [pick,dite_eq_left h]
  exact of_not_not fun hn => hk ⟨_,h.choose_spec.1,x,hx,hn,h.choose_spec.2.trans he.symm⟩

theorem locked [Nonempty X] (S : Finset X) (key : Z → X → E) (c : Z → E)
    (flat : X → Y) (T : ℕ) (w : Tape Z (Batch E I n s) E)
    (hp : ∀ i, w.2.1.1 i ∈ a.present)
    (hk : ¬∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ key w.1 x = key w.1 y)
    (hs : ¬sample (data a π shift (flat ∘ pick S key c)) T w)
    (hc : ¬cancel (data a π shift (flat ∘ pick S key c)) w)
    (x : X) (hx : x ∈ S) (he : key w.1 x = c w.1)
    (herr : error a π shift (flat x) w.1 w.2.1 = 0) : valid a T (flat x) := by
  have h := unique S key c w.1 hk x hx he
  have hu := undo a π shift (flat ∘ pick S key c) T w hp hs hc
  simp only [Function.comp_apply,h] at hu
  exact hu herr

end CST2.ReverseBatch
#print axioms CST2.ReverseBatch.undo
#print axioms CST2.ReverseBatch.unique
#print axioms CST2.ReverseBatch.locked
