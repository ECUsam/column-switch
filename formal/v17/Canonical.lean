import EntryBridge

/-!
The entry experiment of A.3 on its four actual independent coordinates.
Z is the seed tape and B groups the old sample and the remaining batch
randomness. Each fit set's type prevents dependence on a later challenge.
The second and third sets are masked after earlier endpoints.
-/
open Finset
noncomputable section
namespace CST2.Canonical
open EntryBridge

abbrev Law (Z B E : Type) := Z × B × E × E

def hist (Z B E : Type) : ℕ → Setoid (Law Z B E) :=
  Prefix.history (fun w => w.1) (fun w => w.2.1)
    (fun w => w.2.2.1) (fun w => w.2.2.2)

variable {Z B E : Type}

theorem full (u : ℕ) (x y : Law Z B E) :
    (hist Z B E (u+4)).r x y ↔ x = y := by
  constructor
  · intro h
    change (((x.1,x.2.1),x.2.2.1),x.2.2.2) =
      (((y.1,y.2.1),y.2.2.1),y.2.2.2) at h
    obtain ⟨h₃,hs⟩ := Prod.mk.inj h
    obtain ⟨h₂,hr⟩ := Prod.mk.inj h₃
    obtain ⟨hz,hb⟩ := Prod.mk.inj h₂
    exact Prod.ext hz (Prod.ext hb (Prod.ext hr hs))
  · rintro rfl
    exact (hist Z B E (u+4)).refl' x

section
variable [Zero E] [One E] (f₁ : B → Finset Z)
  (f₂ : B × E → Finset Z) (f₃ : B × E × E → Finset Z)

def events : ℕ → Law Z B E → Prop :=
  Prefix.events (fun w => w.1) (fun w => w.2.1)
    (fun w => w.2.2.1) (fun w => w.2.2.2)
    (fun z b => z ∈ f₁ b)
    (fun z b r => (r ≠ 0 ∧ r ≠ 1) ∧ z ∈ f₂ (b,r))
    (fun z b r s => ((r ≠ 0 ∧ r ≠ 1) ∧ (s ≠ 0 ∧ s ≠ 1)) ∧ z ∈ f₃ (b,r,s))

theorem measurable :
    ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x y, (hist Z B E (i+1)).r x y →
      (events f₁ f₂ f₃ i x ↔ events f₁ f₂ f₃ i y) := by
  unfold hist events
  exact Prefix.measurable _ _ _ _ _ _ _

end

variable [Fintype Z] [Fintype B] [Fintype E] [Nonempty Z] [Nonempty B]

/-- Move the seed coordinate to the right for the slice estimate. -/
def slice [Nonempty E] (q : ℚ) (active : B × E × E → Prop)
    (F : B × E × E → Finset Z)
    (hm : ∀ t, active t → ((F t).card : ℚ) ≤ q * Fintype.card Z)
    (hq : 0 ≤ q) : Slice (Law Z B E) q where
  X := B × E × E
  Y := Z
  finX := inferInstance
  finY := inferInstance
  neX := inferInstance
  neY := inferInstance
  e := Equiv.prodComm _ _
  active := active
  B := F
  mass := hm
  nonneg := hq

/-- A.3 gives the unconditional entry probabilities before the A.4
prefix budget is applied. Every active fiber uses its own fit set. -/
theorem entry [Zero E] [One E] (p : ℕ → ℚ)
    (f₁ : B → Finset Z) (f₂ : B × E → Finset Z) (f₃ : B × E × E → Finset Z)
    (h₁ : ∀ b, ((f₁ b).card : ℚ) ≤ p 1 * Fintype.card Z)
    (h₂ : ∀ t : B × E, (t.2 ≠ 0 ∧ t.2 ≠ 1) → ((f₂ t).card : ℚ) ≤ p 2 * Fintype.card Z)
    (h₃ : ∀ t : B × E × E, ((t.2.1 ≠ 0 ∧ t.2.1 ≠ 1) ∧ (t.2.2 ≠ 0 ∧ t.2.2 ≠ 1)) →
      ((f₃ t).card : ℚ) ≤ p 3 * Fintype.card Z)
    (hp : ∀ i ∈ ({1,2,3} : Finset ℕ), 0 ≤ p i) :
    ∀ i ∈ ({1,2,3} : Finset ℕ), Adaptive.prob (events f₁ f₂ f₃ i) ≤ p i := by
  let s₁ : Slice (Law Z B E) (p 1) :=
    slice (p 1) (fun _ => True) (fun t => f₁ t.1)
      (fun t _ => h₁ t.1) (hp 1 (by simp))
  let s₂ : Slice (Law Z B E) (p 2) :=
    slice (p 2) (fun t => t.2.1 ≠ 0 ∧ t.2.1 ≠ 1) (fun t => f₂ (t.1,t.2.1))
      (fun t => h₂ (t.1,t.2.1)) (hp 2 (by simp))
  let s₃ : Slice (Law Z B E) (p 3) :=
    slice (p 3) (fun t => (t.2.1 ≠ 0 ∧ t.2.1 ≠ 1) ∧ (t.2.2 ≠ 0 ∧ t.2.2 ≠ 1))
      f₃ h₃ (hp 3 (by simp))
  have he : three p s₁ s₂ s₃ = events f₁ f₂ f₃ := by
    funext i w
    match i with
    | 0 => rfl
    | 1 =>
      change (True ∧ w.1 ∈ f₁ w.2.1) = (w.1 ∈ f₁ w.2.1)
      exact true_and _
    | 2 => rfl
    | 3 => rfl
    | _ + 4 => rfl
  rw [← he]
  exact entry_three p s₁ s₂ s₃

/-- The A.4 prefix law, with no separate refinement, measurability or
unconditional entry assumptions. -/
theorem canonical [Zero E] [One E] (p : ℕ → ℚ)
    (f₁ : B → Finset Z) (f₂ : B × E → Finset Z) (f₃ : B × E × E → Finset Z)
    (h₁ : ∀ b, ((f₁ b).card : ℚ) ≤ p 1 * Fintype.card Z)
    (h₂ : ∀ t : B × E, (t.2 ≠ 0 ∧ t.2 ≠ 1) → ((f₂ t).card : ℚ) ≤ p 2 * Fintype.card Z)
    (h₃ : ∀ t : B × E × E, ((t.2.1 ≠ 0 ∧ t.2.1 ≠ 1) ∧ (t.2.2 ≠ 0 ∧ t.2.2 ≠ 1)) →
      ((f₃ t).card : ℚ) ≤ p 3 * Fintype.card Z)
    (hp : ∀ i ∈ ({1,2,3} : Finset ℕ), 0 ≤ p i)
    (hcost : PrefixBudget.initialCost p < 1) :
    Adaptive.PrefixBounds (hist Z B E) (events f₁ f₂ f₃) p := by
  refine Adaptive.from_entry (hist Z B E) _ p rfl ?_ (measurable f₁ f₂ f₃)
    (entry p f₁ f₂ f₃ h₁ h₂ h₃ hp) hcost
  unfold hist
  exact Prefix.refinements _ _ _ _

end CST2.Canonical
#print axioms CST2.Canonical.full
#print axioms CST2.Canonical.measurable
#print axioms CST2.Canonical.entry
#print axioms CST2.Canonical.canonical
