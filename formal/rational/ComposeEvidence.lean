import ComposeTruth
import GoodSelection

/-!
Algebraic witnesses for every stream other than the anchor and the
projection. The constructors request no local probability estimates.
After factoring out the residual label, each collision condition is a
deterministic statement about the trace at that particular draw.
-/
open Finset
noncomputable section
namespace RationalSwitch.Compose
open Numeric

variable {I O C X M Y : Type} [DecidableEq I] [Fintype Y]

namespace Stream

inductive Evidence (k l c : Bool) (r : Y → Trace I O C X M) (h : Y → History I)
    (i : I) : Prop
  | idle (safe : ∀ a, ¬ (r a).fault i)
  | power {F Z : Type} [Field F] [Fintype F] [Fintype Z]
      (one : fixed r i .multiplier) (reached : ∀ a, i ∈ (h a).keys)
      (address : PowerAddress k c r i F Z)
  | head {F Z : Type} [Field F] [Fintype F] [Fintype Z]
      (one : fixed r i .head) (tickets : ∀ a, (h a).authorized i false)
      (q : (Fintype.card F : ℚ) = (prime k)^6)
      (view : Y ≃ Z × Indices (headLen l) (headDraws l) × Weights F (headDraws l))
      (S : Z → Finset (Fin (headLen l))) (e : Z → Indices (headLen l) (headDraws l) → F)
      (u : Z → Indices (headLen l) (headDraws l) → Weights F (headDraws l))
      (facts : ∀ z a v o, let p := r (view.symm (z, a, v))
        p.key o .head = i → p.tested o .head → HeadFacts p o a (S z) (e z a) (u z a) v)
  | tail {Z : Type} [Fintype Z]
      (one : fixed r i .tail) (tickets : ∀ a, (h a).authorized i true)
      (view : Y ≃ Z × Indices (points c) (tailDraws c))
      (S : Z → Finset (Fin (points c)))
      (facts : ∀ z a o, let p := r (view.symm (z, a))
        p.key o .tail = i → p.tested o .tail → TailFacts p o a (S z))
  | quadratic {F K Z : Type} [Field F] [Fintype F] [Fintype K] [Fintype Z]
      (stage : Stage) (round : (∃ j, stage = .first j) ∨ (∃ j, stage = .last j))
      (one : fixed r i stage) (reached : ∀ a, i ∈ (h a).keys)
      (q : (Fintype.card F : ℚ) = (prime k)^6)
      (view : Y ≃ Z × F) (data : Z → RoundData F K)
      (facts : ∀ z x o, let p := r (view.symm (z, x))
        p.key o stage = i → p.tested o stage → RoundFacts p o stage (data z) x)
  | linkage {F Z D : Type} [Field F] [Fintype Z] [Fintype D]
      (one : fixed r i .link) (reached : ∀ a, i ∈ (h a).keys)
      (view : Y ≃ Z × D) (data : Z → Readout F (Fin 96) (degree c))
      (point : D → F) (injective : Function.Injective point)
      (size : (Fintype.card D : ℚ) = (prime k)^6 - (prime k)^3 - (prime k)^2 + prime k)
      (bad : ∀ z x, (r (view.symm (z, x))).fault i →
        (data z).collision (Fin (1024 + 3 * degree c)) (point x))

theorem Evidence.law {k l c : Bool} {r : Y → Trace I O C X M} {h : Y → History I}
    {i : I} (e : Evidence k l c r h i) : ReadLaw k l c r h i := by
  cases e with
  | idle safe => exact .idle safe
  | power one reached address => exact .ofRS one reached address
  | head one tickets q view S v u facts =>
    exact .headHits one tickets q view S v u (HeadFacts.hit one view S v u facts)
  | tail one tickets view S facts =>
    exact .tailHits one tickets view S (TailFacts.hit one view S facts)
  | quadratic stage round one reached q view data facts =>
    exact .quadratic stage round one reached q view data
      (RoundFacts.hit stage round one view data facts)
  | linkage one reached view data point inj size bad =>
    have enough : 32 * 32 + degree c + 5 * 32 ≤ Fintype.card (Fin (1024 + 3 * degree c)) := by
      rw [Fintype.card_fin]
      cases c <;> decide
    exact .linkage one reached view data enough point inj size bad

end Stream
end RationalSwitch.Compose

