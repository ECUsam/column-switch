import ComposeRead

/-!
Theorem 5.1, finite probability composition for the two-table profiles.

The final theorem takes a concrete comparison tree, single-address laws,
and the deterministic interface of the verifier. It quantifies over the
true experiment and every finite realization satisfying those inputs.
No global failure probability, expected charge, or endpoint inequality
is assumed. Constructing these interfaces for a particular sponge, log
parser or implementation is outside this theorem.
-/
open Finset
noncomputable section
namespace RationalSwitch.Compose
open Numeric

def bases (c : Bool) : ℚ :=
  ((1 + (2 * 131072 - 1) + (2 * points c - 1) : ℕ) : ℚ)

theorem rates (k l c : Bool) {t : ℚ} (lo : 1 ≤ t) (hi : t ≤ 2^128) :
    Rates t (bases c) betaBound (eta k l c) := by
  obtain ⟨he, hb, bs, hx, ha⟩ := fees k l c
  obtain ⟨_, _, _, _, _, _, cap⟩ := tailRates k c
  refine ⟨lo, hi, Nat.cast_nonneg _, ?_, he, hb, bs, hx, ha⟩
  unfold bases
  exact_mod_cast cap

variable {I O C X M : Type} [DecidableEq I] [Fintype I]
variable {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Profile matching is checked on all simulated tapes. Each local law
ranges over an entire fresh address, even for unfinished proofs. -/
structure Simulation.Profile (s : Simulation A O C X M) (k l c : Bool) : Prop where
  tail : ∀ w, (s.run w).A = 1024 + 3 * degree c
  head : ∀ w, ((s.run w).T : ℚ) = threshold l
  read : ∀ w i, ReadLaw k l c
    (fun a => s.run (Function.update w i a))
    (fun a => s.log (Function.update w i a)) i

omit [Fintype I] [∀ i, Nonempty (A i)] in
theorem Simulation.Profile.tests {s : Simulation A O C X M} {k l c : Bool}
    (p : s.Profile k l c) : s.Tests betaBound (eta k l c) :=
  fun w i => (p.read w i).price (fun a => p.tail (Function.update w i a))

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Under the stated local hypotheses, one extracted parent per commitment
explains all its accepted openings, except with this strictly bounded
probability in the true experiment. See Transcript.Bad for the quantifiers. -/
theorem theorem51 (k l c : Bool) (s : Simulation A O C X M)
    (real : Ω → Transcript O C X M) {t : ℚ} (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (o : s.Oracle t (bases c) (eta k l c))
    (profile : s.Profile k l c) (cmp : s.Compare real t) :
    (∑ x, flag (real x).Bad) / Fintype.card Ω < 522 / 1000 * t / 2^128 :=
  s.bound real (rates k l c lo hi) o profile.tests cmp

#print axioms theorem51

end RationalSwitch.Compose

