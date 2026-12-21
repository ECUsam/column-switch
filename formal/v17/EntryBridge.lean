import ProductAverage
import AdaptivePrefixes

/-!
Appendices A.3 and A.4. After fixing the randomness X other than the
direction seeds Y, apply the exceptional-fit estimate on active slices.
If an earlier endpoint already stopped a branch, its next fitting event
is empty. Different folds may use different decompositions of Ω.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.EntryBridge

structure Slice (Ω : Type) [Fintype Ω] (p : ℚ) where
  X : Type
  Y : Type
  [finX : Fintype X]
  [finY : Fintype Y]
  [neX : Nonempty X]
  [neY : Nonempty Y]
  e : Ω ≃ X × Y
  active : X → Prop
  B : X → Finset Y
  mass : ∀ x, active x → ((B x).card : ℚ) ≤ p * Fintype.card Y
  nonneg : 0 ≤ p

variable {Ω : Type} [Fintype Ω] {p : ℚ}

def Slice.event (s : Slice Ω p) (ω : Ω) : Prop :=
  s.active (s.e ω).1 ∧ (s.e ω).2 ∈ s.B (s.e ω).1

theorem Slice.inactive (s : Slice Ω p) {ω : Ω} (h : ¬ s.active (s.e ω).1) :
    ¬ s.event ω := fun he => h he.1

/-- The product bijection gives the uniform entry law. No assumption on
the size of the exceptional set is needed on inactive branches. -/
theorem Slice.prob_le (s : Slice Ω p) :
    Adaptive.prob s.event ≤ p := by
  let _ := s.finX
  let _ := s.finY
  let _ := s.neX
  let _ := s.neY
  let B' := fun x => if s.active x then s.B x else ∅
  refine ProductAverage.average s.e s.event B' p ?_ ?_
  · intro x y he
    change s.active (s.e (s.e.symm (x,y))).1 ∧
      (s.e (s.e.symm (x,y))).2 ∈ s.B (s.e (s.e.symm (x,y))).1 at he
    rw [s.e.apply_symm_apply] at he
    simpa only [B', ite_eq_left he.1] using he.2
  · intro x
    by_cases h : s.active x
    · simpa only [B', ite_eq_left h] using s.mass x h
    · simp only [B', ite_eq_right h, card_empty, Nat.cast_zero]
      exact mul_nonneg s.nonneg (Nat.cast_nonneg _)

/-- General entry law for a family indexed by all stages. -/
theorem prefix_family (h : ℕ → Setoid Ω) (p : ℕ → ℚ) (s : ∀ i, Slice Ω (p i))
    (hzero : h 0 = ⊤) (refines : ∀ u, h (u+1) ≤ h u)
    (meas : ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x y, (h (i+1)).r x y →
      ((s i).event x ↔ (s i).event y))
    (hcost : PrefixBudget.initialCost p < 1) :
    Adaptive.PrefixBounds h (fun i => (s i).event) p :=
  Adaptive.from_entry h _ p hzero refines meas (fun i _ => (s i).prob_le) hcost

variable (p : ℕ → ℚ)
  (s₁ : Slice Ω (p 1)) (s₂ : Slice Ω (p 2)) (s₃ : Slice Ω (p 3))

/-- Only the three actual folds need a slice certificate. -/
def three : ℕ → Ω → Prop
  | 1 => s₁.event
  | 2 => s₂.event
  | 3 => s₃.event
  | _ => fun _ => False

theorem entry_three (i : ℕ) (hi : i ∈ ({1,2,3} : Finset ℕ)) :
    Adaptive.prob (three p s₁ s₂ s₃ i) ≤ p i := by
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact s₁.prob_le
  · exact s₂.prob_le
  · exact s₃.prob_le

/-- Prefix bounds from the three actual slice estimates and the
history-measurability conditions at their decision times. -/
theorem prefix_three (h : ℕ → Setoid Ω) (p : ℕ → ℚ)
    (s₁ : Slice Ω (p 1)) (s₂ : Slice Ω (p 2)) (s₃ : Slice Ω (p 3))
    (hzero : h 0 = ⊤) (refines : ∀ u, h (u+1) ≤ h u)
    (meas : ∀ i ∈ ({1,2,3} : Finset ℕ), ∀ x y, (h (i+1)).r x y →
      (three p s₁ s₂ s₃ i x ↔ three p s₁ s₂ s₃ i y))
    (hcost : PrefixBudget.initialCost p < 1) :
    Adaptive.PrefixBounds h (three p s₁ s₂ s₃) p :=
  Adaptive.from_entry h _ p hzero refines meas (entry_three p s₁ s₂ s₃) hcost

end CST2.EntryBridge
#print axioms CST2.EntryBridge.Slice.inactive
#print axioms CST2.EntryBridge.Slice.prob_le
#print axioms CST2.EntryBridge.prefix_family
#print axioms CST2.EntryBridge.entry_three
#print axioms CST2.EntryBridge.prefix_three
