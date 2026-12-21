import Direction
import DirectionCompare
import DrawLaw

/-! The printed and improved entry bounds with no direction premise.
The five-draw version keeps the last challenge hidden from all events. -/
open Finset
noncomputable section
namespace CST2.EntryClosed
open FoldStage ReplyModel
set_option maxHeartbeats 1800000

theorem strong_direction (E : Type) [Field E] [Fintype E] (m R : ℕ) :
    SharpFit.StrongDirection E m R :=
  fun _ h1 h2 => Direction.sharp h1 h2

variable {E B V₁ V₂ V₃ U₁ U₂ U₃ : Type}
  [Field E] [Fintype E] [Fintype B] [Nonempty B]
  [AddCommGroup V₁] [Module E V₁] [Fintype V₁]
  [AddCommGroup V₂] [Module E V₂] [Fintype V₂]
  [AddCommGroup V₃] [Module E V₃] [Fintype V₃]
  [AddCommGroup U₁] [Module E U₁]
  [AddCommGroup U₂] [Module E U₂]
  [AddCommGroup U₃] [Module E U₃]
  {n Z T L m R : ℕ}
  (strong packed : Bool) (k : ℕ)
  (s₁ : Table E V₁ U₁ B n Z T L R)
  (s₂ : Table E V₂ U₂ (B × E) n Z T L R)
  (s₃ : Table E V₃ U₃ (B × E × E) n Z T L R)
  (e₁ : (Fin m → E) ≃ₗ[E] Pair E V₁)
  (e₂ : (V₁ →ₗ[E] E) ≃ₗ[E] Pair E V₂)
  (e₃ : (V₂ →ₗ[E] E) ≃ₗ[E] Pair E V₃)
  [FiniteDimensional E V₁] [FiniteDimensional E V₂] [FiniteDimensional E V₃]

/-- Paper version, retaining the product in the numerator. -/
theorem original (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34) :
    ∀ i ∈ ({1,2,3} : Finset ℕ),
      Adaptive.prob (AppendixA3.events packed k s₁ s₂ s₃ e₁ e₂ e₃ i) ≤
        AppendixA3.budget strong packed (Fintype.card E) n Z T L m R k i :=
  AppendixA3.appendixA3 strong packed k s₁ s₂ s₃ e₁ e₂ e₃ hZT hT hR
    (Direction.lemmaA2 E m R)

/-- The power numerator, valid with either rank cutoff. -/
theorem entry (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34) :
    ∀ i ∈ ({1,2,3} : Finset ℕ),
      Adaptive.prob (AppendixA3.events packed k s₁ s₂ s₃ e₁ e₂ e₃ i) ≤
        SharpEntry.budget strong packed (Fintype.card E) n Z T L m R k i :=
  SharpEntry.entry strong packed k s₁ s₂ s₃ e₁ e₂ e₃ hZT hT hR
    (strong_direction E m R)

theorem on_tape (hZT : Z < T) (hT : T ≤ n) (hR : R = 27 ∨ R = 34) :
    ∀ i ∈ ({1,2,3} : Finset ℕ),
      Adaptive.prob (fun x : DrawLaw.Tape (Fin R → E) B E =>
        AppendixA3.events packed k s₁ s₂ s₃ e₁ e₂ e₃ i (DrawLaw.drop x)) ≤
        SharpEntry.budget strong packed (Fintype.card E) n Z T L m R k i := by
  intro i hi
  exact (DrawLaw.pull (AppendixA3.events packed k s₁ s₂ s₃ e₁ e₂ e₃ i)).trans_le
    (entry strong packed k s₁ s₂ s₃ e₁ e₂ e₃ hZT hT hR i hi)

end CST2.EntryClosed
#print axioms CST2.EntryClosed.strong_direction
#print axioms CST2.EntryClosed.original
#print axioms CST2.EntryClosed.entry
#print axioms CST2.EntryClosed.on_tape
