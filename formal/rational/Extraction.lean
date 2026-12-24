import ComposeDirect
import GateLaw
import JointFreeze
import JointReplay

/-!
Theorem 5.1 at the level of a finite, typed execution. An implementation
instantiation owes the parser, address and trace refinements, plus a replay
of the two experiments. No total error inequality or ideal-oracle distance
is a field of Execution. This statement is conditional on those refinements.
-/
open Finset
noncomputable section
namespace RationalSwitch
open Compose

variable {I O C X M Ω H R : Type} [DecidableEq I] [Fintype I]
variable {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
variable [Fintype Ω] [Nonempty Ω]

abbrev Digest := Fin (2^256)

structure Execution (k l c : Bool) (s : Simulation A O C X M)
    (real : Ω → Transcript O C X M) (t : ℚ) (parser : Joint.Parser A Digest H R) : Prop where
  valid : ∀ w, (s.log w).Valid t
  checks : ∀ w, ¬ (s.run w).stopped → (s.run w).Checks
  parse : parser.Parses s (bases c)
  gates : Decisions s.log t
  reads : s.Evidence k l c
  replay : Joint.Replay s real t univ univ ∅

/-- Probability over actual executions, including all accepted openings
of each commitment, conditional only on the stated model refinements.
This quantifies over both fields and both choices at each table. -/
theorem extraction {k l c : Bool} {s : Simulation A O C X M}
    {real : Ω → Transcript O C X M} {t : ℚ} {parser : Joint.Parser A Digest H R}
    (lo : 1 ≤ t) (hi : t ≤ 2^128) (model : Execution k l c s real t parser) :
    (∑ x, flag (real x).Bad) / Fintype.card Ω < 522 / 1000 * t / 2^128 := by
  obtain ⟨work, repeated, guessed⟩ := model.gates.fibres (Numeric.fees k l c).1
  have oracle : s.Oracle t (bases c) (Numeric.eta k l c) :=
    ⟨model.valid, model.checks, parser.freeze s (Fintype.card_fin _) model.parse,
      work, repeated, guessed⟩
  exact Compose.theorem51 k l c s real lo hi oracle model.reads.profile
    (model.replay.compare lo hi)

end RationalSwitch
