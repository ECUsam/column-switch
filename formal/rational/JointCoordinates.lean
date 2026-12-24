import JointReplay
import JointRetry

/-!
Building replay splits from fresh product coordinates. The accepted label of
a finite rejection stream has a product representation even after retaining
the entire pattern of failures. This allows the remaining randomness to be
used as a residual seed in a single-address test.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint

variable {X D Z I : Type}

namespace Split

/-- No history constraint depends on the selected answer. All other data,
including partial observations of the rest of a seed, stay in the residue. -/
theorem ofFresh (s : Finset X) (allowed : Finset D) (view : X ≃ allowed × Z)
    (fresh : ∀ x ∈ s, ∀ d : allowed, view.symm (d, (view x).2) ∈ s) :
    Split s (fun x => (view x).1.val) allowed := by
  let W := {z : Z // ∃ x ∈ s, (view x).2 = z}
  let f : s → allowed × W := fun x =>
    ((view x.val).1, ⟨(view x.val).2, x.val, x.property, rfl⟩)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (view.injective (Prod.ext (Prod.mk.inj h).1
        (congrArg (fun p : allowed × W => p.2.val) h)))
    · rintro ⟨d, z, x, hx, rfl⟩
      refine ⟨⟨_, fresh x hx d⟩, ?_⟩
      apply Prod.ext
      · simp only [f, Equiv.apply_symm_apply]
      · exact Subtype.ext (by simp only [f, Equiv.apply_symm_apply])
  exact ⟨W, Equiv.ofBijective f bij, fun _ => rfl⟩

/-- A rate or digest coordinate in an adaptive cell. Its seed can itself
encode the answer and unused bits, and the alphabet can be a proper subset. -/
theorem ofTable [DecidableEq I] {A : I → Type} (s : Finset (∀ i, A i))
    (i : I) (allowed : Finset D) (layout : A i ≃ allowed × Z)
    (fresh : ∀ w ∈ s, ∀ v, Function.update w i v ∈ s) :
    Split s (fun w => (layout (w i)).1.val) allowed := by
  let view := ((Equiv.piSplitAt i A).trans (Equiv.prodCongr layout (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)
  refine ofFresh s allowed view ?_
  intro w hw d
  let v := layout.symm (d, (layout (w i)).2)
  have eq : view.symm (d, (view w).2) = Function.update w i v := by
    apply view.injective
    rw [Equiv.apply_symm_apply]
    change (d, (layout (w i)).2, fun j : {j // j ≠ i} => w j.val) =
      ((layout (Function.update w i v i)).1, (layout (Function.update w i v i)).2,
        fun j : {j // j ≠ i} => Function.update w i v j.val)
    simp only [Function.update_self, v, Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext rfl (funext fun j =>
      (Function.update_of_ne j.property _ _).symm))
  rw [eq]
  exact fresh w hw v

def all [Fintype D] : D ≃ (univ : Finset D) where
  toFun d := ⟨d, mem_univ _⟩
  invFun d := d.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem ofBlock [DecidableEq I] [Fintype D] {A : I → Type} (s : Finset (∀ i, A i))
    (i : I) (layout : A i ≃ D × Z) (fresh : ∀ w ∈ s, ∀ v, Function.update w i v ∈ s) :
    Split s (fun w => (layout (w i)).1) univ :=
  ofTable s i univ (layout.trans (Equiv.prodCongr all (Equiv.refl _))) fresh

end Split

/-- Reindex a block of independent draws and their residual seeds jointly. -/
def batch {P Q W : I → Type} (layout : ∀ i, P i ≃ Q i × W i) :
    (∀ i, P i) ≃ (∀ i, Q i) × (∀ i, W i) where
  toFun w := (fun i => (layout i (w i)).1, fun i => (layout i (w i)).2)
  invFun x i := (layout i).symm (x.1 i, x.2 i)
  left_inv w := by funext i; simp
  right_inv x := by simp

namespace Retry
variable {Y : Type}

/-- Exchange an accepted label with a fixed reference label inside each
rejection stratum. The resulting residue records the rejection count and
is independent of the displayed label. -/
theorem factor [Fintype X] [Fintype Y] [Nonempty Y] {decode : X → Option Y}
    (h : Fair decode) (n : ℕ) :
    ∃ (Z : Type) (_ : Fintype Z) (e : Tape X Y n ≃ Z × Y) (pattern : Z → ℕ),
      ∀ w, draw decode n w = (pattern (e w).1, (e w).2) := by
  let y₀ := Classical.arbitrary Y
  let Z := {w : Tape X Y n // (draw decode n w).2 = y₀}
  let p := fun y => Equiv.swap y y₀
  let e := fun y => rename n (Classical.choose (h (p y))) (p y)
  have act (y : Y) (w : Tape X Y n) :
      draw decode n (e y w) = ((draw decode n w).1, p y (draw decode n w).2) :=
    equivariant (Classical.choose_spec (h (p y))) n w
  let val := fun w => (draw decode n w).2
  have toRef (w : Tape X Y n) : val (e (val w) w) = y₀ := by simp [val, act, p]
  let f : Tape X Y n → Z × Y := fun w => (⟨_, toRef w⟩, val w)
  have inv (z : Z) (y : Y) : val ((e y).symm z.val) = y := by
    apply (p y).injective
    have eq := congrArg Prod.snd (act y ((e y).symm z.val))
    rw [Equiv.apply_symm_apply] at eq
    exact eq.symm.trans (z.property.trans (Equiv.swap_apply_left y y₀).symm)
  have bij : Function.Bijective f := by
    constructor
    · intro w v h
      have eq : val w = val v := (Prod.mk.inj h).2
      have hz : e (val w) w = e (val v) v := congrArg (fun x : Z × Y => x.1.val) h
      rw [eq] at hz
      exact (e _).injective hz
    · rintro ⟨z, y⟩
      refine ⟨(e y).symm z.val, Prod.ext (Subtype.ext ?_) (inv z y)⟩
      change e (val ((e y).symm z.val)) ((e y).symm z.val) = z.val
      rw [inv, Equiv.apply_symm_apply]
  refine ⟨Z, inferInstance, Equiv.ofBijective f bij, fun z => (draw decode n z.val).1, ?_⟩
  intro w
  change draw decode n w = ((draw decode n (e (val w) w)).1, val w)
  rw [act]

end Retry
end RationalSwitch.Joint
