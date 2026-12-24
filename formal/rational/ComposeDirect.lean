import Compose
import ComposeEvidence
import HeadRead

/-!
Algebraic version of the finite extraction theorem. An address supplies
the concrete data for the applicable first-use test. Its mass bound is
proved by the corresponding counting or algebraic theorem. The remaining
interfaces are the oracle implementation, its comparison with the true
experiment, and deterministic trace and address semantics.
-/
open Finset
noncomputable section
namespace RationalSwitch.Compose
open Numeric

variable {I O C X M : Type} [DecidableEq I] [Fintype I]
variable {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Every stream has a deterministic witness at each residual tape. The
same data must work for all eligible continuations of that address. -/
structure Simulation.Evidence (s : Simulation A O C X M) (k l c : Bool) : Prop where
  tail : ∀ w, (s.run w).A = 1024 + 3 * degree c
  head : ∀ w, ((s.run w).T : ℚ) = threshold l
  read : ∀ w i,
    Head.Evidence k l c (fun a => s.run (Function.update w i a))
      (fun a => s.log (Function.update w i a)) i ∨
    Stream.Evidence k l c (fun a => s.run (Function.update w i a))
      (fun a => s.log (Function.update w i a)) i

omit [Fintype I] [∀ i, Nonempty (A i)] in
theorem Simulation.Evidence.profile {s : Simulation A O C X M} {k l c : Bool}
    (p : s.Evidence k l c) : s.Profile k l c where
  tail := p.tail
  head := p.head
  read w i := (p.read w i).elim Head.Evidence.law Stream.Evidence.law

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem theorem51Direct (k l c : Bool) (s : Simulation A O C X M)
    (real : Ω → Transcript O C X M) {t : ℚ} (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (o : s.Oracle t (bases c) (eta k l c))
    (proofs : s.Evidence k l c) (cmp : s.Compare real t) :
    (∑ x, flag (real x).Bad) / Fintype.card Ω < 522 / 1000 * t / 2^128 :=
  theorem51 k l c s real lo hi o proofs.profile cmp

#print axioms theorem51Direct

end RationalSwitch.Compose

