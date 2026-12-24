import Joint

/-!
A finite adaptive strategy with labelled first reads. An address can contain an
entire stream, not only its first block. The label H records the state just
before the read. Stopping at a charged input is a leaf of the continuation.
The value returned on repeated reads always comes from the same tape.
-/
open Finset
noncomputable section
namespace RationalSwitch.Joint

variable {I : Type} {A : I → Type} {H R : Type}

inductive Program (A : I → Type) (H R : Type)
  | done (r : R)
  | ask (i : I) (h : H) (next : A i → Program A H R)

namespace Program

def run (p : Program A H R) (w : ∀ i, A i) : R :=
  match p with
  | .done r => r
  | .ask i _ next => run (next (w i)) w

variable [DecidableEq I]

def first (p : Program A H R) (w : ∀ i, A i) (i : I) : Option H :=
  match p with
  | .done _ => none
  | .ask j h next => if j = i then some h else first (next (w j)) w i

/-- Resampling the whole stream preserves the fact of the first read and
the exact state before it, even when the two runs finish differently. -/
theorem first_update (p : Program A H R) (w : ∀ i, A i) (i : I) (a : A i) :
    first p (Function.update w i a) i = first p w i := by
  induction p with
  | done => rfl
  | ask j h next ih =>
    by_cases he : j = i
    · simp [first, he]
    · simp only [first, ite_eq_right he, Function.update_of_ne he]
      exact ih (w j)

/-- First-use loss can depend on the other coordinates even when they have
not yet been read. No test conditions on subsequent success of the run. -/
def charge (p : Program A H R) (test : I → H → (∀ j, A j) → ℚ)
    (w : ∀ i, A i) (i : I) : ℚ :=
  match p.first w i with
  | none => 0
  | some h => test i h w

variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Reachability of a state is enough to apply its local estimate. -/
theorem adaptive (p : Program A H R)
    (test fee : I → H → (∀ j, A j) → ℚ)
    (fresh : ∀ (w : ∀ i, A i) (i : I) (h : H), p.first w i = some h →
      (∑ a : A i, test i h (Function.update w i a)) ≤
        (Fintype.card (A i) : ℚ) * fee i h w) :
    (∑ w : (∀ i, A i), ∑ i : I, p.charge test w i) ≤
      ∑ w : (∀ i, A i), ∑ i : I, p.charge fee w i := by
  apply firstRead
  intro w i
  cases eq : p.first w i with
  | none => simp [charge, first_update, eq]
  | some h => simpa only [charge, first_update, eq] using fresh w i h eq

/-- Both a random stopping time and an arbitrary postprocessing of the final
state are allowed. The pathwise inequality is the deterministic event cover. -/
theorem stopped (p : Program A H R) (loss : R → ℚ)
    (test fee : I → H → (∀ j, A j) → ℚ)
    (cover : ∀ w, loss (p.run w) ≤ ∑ i, p.charge test w i)
    (fresh : ∀ (w : ∀ i, A i) (i : I) (h : H), p.first w i = some h →
      (∑ a : A i, test i h (Function.update w i a)) ≤
        (Fintype.card (A i) : ℚ) * fee i h w) :
    (∑ w : (∀ i, A i), loss (p.run w)) ≤
      ∑ w : (∀ i, A i), ∑ i : I, p.charge fee w i :=
  (sum_le_sum (fun w _ => cover w)).trans (p.adaptive test fee fresh)

end Program
end RationalSwitch.Joint
