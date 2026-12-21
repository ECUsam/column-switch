import WitnessUpper
import WitnessLower
import Fit

/-! A.3 on each fixed slice of the non-direction randomness. The
candidate list, ordinary spans and witness families are fixed on the
slice. Neither the polynomial reply nor the exceptional matches need be
fixed before the seed. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.SingleReply
open Witness RowSpan Retain Exceptional
set_option maxHeartbeats 1400000

def free (first : Bool) : ℕ := if first then 4 else 3

def p (strong first : Bool) (Q n Z T L m R : ℕ) (S : ℕ → ℕ) : ℚ :=
  let a := free first
  let J := R+a
  ∑ j ∈ Icc 2 J, count strong Q n L (rate n Z T) S J j *
    Eliminate.cost Q m (j-a) / WitnessMass.denom S j

variable {E P V I U : Type} [Field E] [Fintype E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [AddCommGroup U] [Module E U] [Fintype I] [Fintype P]
  {r : P → E} {y : P → V} {D : I → V →ₗ[E] U} {F₀ F₁ : I → U}
  {present : Finset I} {Z T L m R : ℕ} {S : ℕ → ℕ}

/-- Conditional count on a slice, first or later fold, printed or
strengthened rank cutoff. Direction is the precise A.2 estimate. -/
theorem normalized (strong first : Bool) (h : Data r y D F₀ F₁ present Z T L)
    (dir : Eliminate.Direction E m R) (hs : Schedule S (R + free first))
    (G : (Fin m → E) →ₗ[E] ((V →ₗ[E] E) × (V →ₗ[E] E)))
    (hd : Function.Surjective G)
    (B : (Fin R → E) →ₗ[E] (P → E)) (b : P → E) :
    ((event r (Fit.fits first r y G B b) (S (R+free first))).card:ℚ) ≤
      p strong first (Fintype.card E) (Fintype.card I) Z T L m R S *
        Fintype.card (Fin R → E) := by
  let J := R+free first
  let W := witnesses r y strong (Fintype.card I) (rate (Fintype.card I) Z T) S J
  let fit := Fit.fits first r y G B b
  refine WitnessMass.bound W (linked fit) J S hs.inc
    (count strong (Fintype.card E) (Fintype.card I) L (rate (Fintype.card I) Z T) S J)
    (fun j => Eliminate.cost (Fintype.card E) m (j-free first)) _
    (lower h strong hs fit) (fun j _ => upper h strong S J j)
    (fun _ _ => Eliminate.cost_nonneg ..) ?_
  intro j hj w hw
  apply Fit.bound first r y G B b w dir hd (mem_Icc.mp hj).2 (mem_witnesses.mp hw).1
  exact fun _ hz => (mem_filter.mp hz).2

end CST2.SingleReply
#print axioms CST2.SingleReply.normalized
