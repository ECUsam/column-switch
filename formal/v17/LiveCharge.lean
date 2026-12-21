import TapeFees
import SwitchPort

/-! Restore the prefix guard that selects the first potential crossing.
The extracted support only refers to the raw tests. Their disjunction
implies one of the five payable, still live events on the same tape. -/
open scoped Classical
noncomputable section
namespace CST2.LiveCharge
open DrawLaw TapeFees Charges Potential
set_option maxHeartbeats 1100000

variable {Z B E : Type} [Fintype Z] [Fintype B] [Fintype E]
  (A : ℕ → Tape Z B E → Prop) (l s c : Tape Z B E → Prop)
  (f : ℕ → Tape Z B E → Prop)

def enabled (w : Tape Z B E) (j : Fin 5) : Prop :=
  V (hist Z B E) A δ j w < 1 ∧ eventAt A l s c f j w

theorem cover (w : Tape Z B E) (init : V (hist Z B E) A δ 0 w < 1)
    (bad : l w ∨ s w ∨ c w ∨ f 1 w ∨ f 2 w ∨ f 3 w) :
    ∃ j : Fin 5, enabled A l s c f w j := by
  by_contra h
  have hn (j : Fin 5) (hj : V (hist Z B E) A δ j w < 1) :
      ¬ eventAt A l s c f j w := fun he => h ⟨j,hj,he⟩
  have h₀ := hn 0 init
  have h₁ := hn 1 (lt_of_not_ge fun hc => h₀ (.inr hc))
  have h₂ := hn 2 (lt_of_not_ge fun hc => h₁ (.inr hc))
  have h₃ := hn 3 (lt_of_not_ge fun hc => h₂ (.inr hc))
  have h₄ := hn 4 (lt_of_not_ge fun hc => h₃ (.inr hc))
  rcases bad with b|b|b|b|b|b
  · exact h₀ (.inl b)
  · exact h₁ (.inl (.inl b))
  · exact h₁ (.inl (.inr b))
  · exact h₂ (.inl b)
  · exact h₃ (.inl b)
  · exact h₄ b

theorem five {p : ℕ → ℚ} (h : Adaptive.PrefixBounds (hist Z B E) A p)
    (w : Tape Z B E) (bad : l w ∨ s w ∨ c w ∨ f 1 w ∨ f 2 w ∨ f 3 w) :
    ∃ j : Fin 5, enabled A l s c f w j :=
  cover A l s c f w (h.1 w).2 bad

end CST2.LiveCharge
#print axioms CST2.LiveCharge.cover
#print axioms CST2.LiveCharge.five
