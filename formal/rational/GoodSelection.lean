import GoodRS
import ComposeRead

/-!
A multiplier address instantiated with the actual partial word and matches.
The tape decomposition and the meaning of the verifier log are inputs. The
common-denominator implication and the probability bound are derived.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Compose
open Numeric

variable {I O C X M Y F Z : Type} [Field F] [Fintype F] {k l c : Bool}
  {r : Y → Trace I O C X M} {i : I}

abbrev FirstPolynomial (F : Type) (c : Bool) := Fin (1024 + degree c) → F

/-- Full set of genuine matches of a degree-bounded polynomial. -/
def firstMatches (x : Fin (points c) → F) (U : Fin 96 → Fin (points c) → F)
    (domain : Finset (Fin (points c))) (ω : Draws F c) (q : FirstPolynomial F c) :=
  Good.matchesOn x U domain ω (q, domain)

/-- Words, domains and distinct evaluation points depend only on the residual
label. The response itself may depend on the entire fresh address and on
the opening. The two equalities record the exact interpretation of the trace. -/
structure PowerAddress (k c : Bool) (r : Y → Trace I O C X M) (i : I)
    (F Z : Type) [Field F] [Fintype F] where
  fieldSize : (Fintype.card F : ℚ) = prime k
  repr : Y ≃ Z × Draws F c
  x : Z → Fin (points c) → F
  distinct : ∀ z, Function.Injective (x z)
  U : Z → Fin 96 → Fin (points c) → F
  domain : Z → Finset (Fin (points c))
  reply : Y → O → FirstPolynomial F c
  readout : ∀ z ω o, let y := repr.symm (z, ω)
    let S := firstMatches (x z) (U z) (domain z) ω (reply y o)
    (r y).key o .multiplier = i → (r y).tested o .multiplier →
      (r y).firstSupport o = S.image Fin.val ∧
        ((r y).represented o ↔ Good.Common (1024 + degree c) (degree c) (x z) (U z) S)

/-- Constructs Selection without a Geometry hypothesis. -/
def Selection.ofRS (a : PowerAddress k c r i F Z) :
    Selection k c r i F Z (FirstPolynomial F c) where
  fieldSize := a.fieldSize
  repr := a.repr
  support z := firstMatches (a.x z) (a.U z) (a.domain z)
  common z := Good.Common (1024 + degree c) (degree c) (a.x z) (a.U z)
  geometry z := by
    have hp : degree c + 1 < Fintype.card F := by
      have h : ((degree c + 1 : ℕ) : ℚ) < Fintype.card F := by
        rw [a.fieldSize]
        cases k <;> cases c <;> decide +kernel
      exact_mod_cast h
    apply Good.rs_geometry (a.distinct z) (by omega) (by decide)
      (by cases c <;> decide) (by omega) hp (a.U z)
    exact fun _ q => ⟨q, fun _ hi => (mem_filter.mp hi).2⟩
  realize := by
    intro z ω o p hk ht
    obtain ⟨e, rep⟩ := a.readout z ω o hk ht
    refine ⟨a.reply (a.repr.symm (z, ω)) o, ?_, rep.mpr⟩
    unfold p
    rw [e, card_image_of_injective _ Fin.val_injective]

/-- Entry point into the composition theorem's profile. -/
theorem ReadLaw.ofRS [DecidableEq I] [Fintype Y] [Fintype Z] {h : Y → History I}
    (one : fixed r i .multiplier) (reached : ∀ a, i ∈ (h a).keys)
    (a : PowerAddress k c r i F Z) : ReadLaw k l c r h i :=
  .selection one reached (Selection.ofRS a)

end RationalSwitch.Compose
