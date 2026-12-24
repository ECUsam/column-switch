import Joint

/-!
Finite-horizon rejection sampling. Reserve a uniform fallback label for an
unfinished stream. A successful label is unchanged by the fallback. Every
label has the same mass on each rejection pattern, including exhaustion.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint.Retry

variable {X Y : Type}

/-- Equivariance of one attempt under relabelling of successful outcomes. -/
def Fair (decode : X → Option Y) : Prop :=
  ∀ p : Equiv.Perm Y, ∃ e : Equiv.Perm X, ∀ x, decode (e x) = (decode x).map p

/-- A decoder with a reject set and the same number of encodings of every
accepted label. The auxiliary component can contain the ignored high bits. -/
def decodeSplit {E D : Type} (layout : X ≃ E ⊕ (Y × D)) (x : X) : Option Y :=
  match layout x with
  | .inl _ => none
  | .inr v => some v.1

theorem fairSplit {E D : Type} (layout : X ≃ E ⊕ (Y × D)) : Fair (decodeSplit layout) := by
  intro p
  let q := Equiv.sumCongr (Equiv.refl E) (Equiv.prodCongr p (Equiv.refl D))
  refine ⟨(layout.trans q).trans layout.symm, fun x => ?_⟩
  simp only [decodeSplit, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases layout x <;> rfl

abbrev Tape (X Y : Type) (n : ℕ) := (Fin n → X) × Y

/-- The first component counts preceding rejections. It equals n exactly
on exhaustion. Only this last case consults the final uniform coordinate. -/
def draw (decode : X → Option Y) : (n : ℕ) → Tape X Y n → ℕ × Y
  | 0, w => (0, w.2)
  | n + 1, w =>
    match decode (w.1 0) with
    | some y => (0, y)
    | none =>
      let r := draw decode n (fun i => w.1 i.succ, w.2)
      (r.1 + 1, r.2)

def rename (n : ℕ) (e : Equiv.Perm X) (p : Equiv.Perm Y) : Equiv.Perm (Tape X Y n) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (Fin n)) e) p

theorem equivariant {decode : X → Option Y} {e : Equiv.Perm X} {p : Equiv.Perm Y}
    (h : ∀ x, decode (e x) = (decode x).map p) (n : ℕ) (w : Tape X Y n) :
    draw decode n (rename n e p w) =
      ((draw decode n w).1, p (draw decode n w).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change draw decode (n+1) (fun i => e (w.1 i), p w.2) = _
    simp only [draw, h]
    cases eq : decode (w.1 0) with
    | some => rfl
    | none =>
      have hs := ih (fun i => w.1 i.succ, w.2)
      change draw decode n (fun i => e (w.1 i.succ), p w.2) = _ at hs
      simp only [Option.map_none, hs]

variable [Fintype X] [Fintype Y] {decode : X → Option Y}

/-- Identical label mass for each fixed rejection pattern. The weight g can
pick a pattern of interest without dividing by a possibly zero probability. -/
theorem label (h : Fair decode) (n : ℕ) (a : Y) (g : ℕ → ℚ) :
    (Fintype.card Y : ℚ) *
      (∑ w : Tape X Y n, if (draw decode n w).2 = a then g (draw decode n w).1 else 0) =
        ∑ w : Tape X Y n, g (draw decode n w).1 := by
  let mass := fun b => ∑ w : Tape X Y n,
    if (draw decode n w).2 = b then g (draw decode n w).1 else 0
  have same (b : Y) : mass a = mass b := by
    let p := Equiv.swap a b
    obtain ⟨e, he⟩ := h p
    have hp (y : Y) : p y = b ↔ y = a := by
      rw [show p y = b ↔ p y = p a by simp [p], p.injective.eq_iff]
    unfold mass
    rw [← Equiv.sum_comp (rename n e p) (fun w =>
      if (draw decode n w).2 = b then g (draw decode n w).1 else 0)]
    simp only [equivariant he, hp]
  calc
    _ = ∑ _ : Y, mass a := by simp only [mass, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ b, mass b := sum_congr rfl (fun b _ => same b)
    _ = _ := by unfold mass; rw [sum_comm]; simp

/-- A test may vary with the entire rejection pattern. -/
theorem uniform (h : Fair decode) (n : ℕ) (f : ℕ → Y → ℚ) :
    (Fintype.card Y : ℚ) *
      (∑ w : Tape X Y n, f (draw decode n w).1 (draw decode n w).2) =
        ∑ w : Tape X Y n, ∑ b : Y, f (draw decode n w).1 b := by
  rw [sum_comm (f := fun w b => f (draw decode n w).1 b)]
  have hl := fun b => label h n b (fun k => f k b)
  simp_rw [← hl]
  rw [← mul_sum, sum_comm (s := (univ : Finset Y))]
  simp

end RationalSwitch.Joint.Retry
