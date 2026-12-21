import Mathlib.Data.Fintype.Basic

/-! A supply records a key, the full typed test and the decoded value.
It is independent of any machine state and clock. Supplies may grow
without changing tests already available to a transcript. -/
namespace CST2.FlowNeedBase

abbrev Supply (J : Type) :=
  ∀ (_ : J) {X : Type} [Fintype X], (X → Prop) → X → Prop

variable {J : Type} {S S' S'' : Supply J}

def Extends (S S' : Supply J) : Prop :=
  ∀ (k : J) {X : Type} [Fintype X] (f : X → Prop) (x : X), S k f x → S' k f x

def One (S : Supply J) {X : Type} [Fintype X] (f : X → Prop) (x : X) : Prop :=
  ∃ k, S k f x

theorem refl (S : Supply J) : Extends S S := by
  intro _ _ _ _ _ h
  exact h

theorem trans (a : Extends S S') (b : Extends S' S'') : Extends S S'' := by
  intro k X _ f x h
  exact b k f x (a k f x h)

theorem one (h : Extends S S') {X : Type} [Fintype X] {f : X → Prop} {x : X}
    (a : One S f x) : One S' f x := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k,h k f x hk⟩
end CST2.FlowNeedBase
#print axioms CST2.FlowNeedBase.refl
#print axioms CST2.FlowNeedBase.trans
#print axioms CST2.FlowNeedBase.one
