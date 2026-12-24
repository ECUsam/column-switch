import CheckedVisible

/-! The parser reads the prefix preceding the first occurrence at i,
then the value at that occurrence. Later cache hits are immaterial. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Visible
variable {I : Type} {V : I → Type} [DecidableEq I]

def before (i : I) (xs : List (Sigma V)) :=
  xs.takeWhile fun x => x.1 != i

def answer (i : I) : List (Sigma V) → Option (V i)
  | [] => none
  | x :: xs => if h : x.1 = i then some (h ▸ x.2) else answer i xs

theorem before_trace (w : Tape V) (l : List I) (i : I) :
    before i (Merkle.tracePrefix w l) = Merkle.tracePrefix w (Journal.earlier l i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      simp [before, Merkle.tracePrefix, Journal.earlier]
    · simp [before, Merkle.tracePrefix, Journal.earlier, h] at ih ⊢
      exact ih

theorem answer_trace (w : Tape V) (l : List I) (i : I) :
    answer i (Merkle.tracePrefix w l) = if i ∈ l then some (w i) else none := by
  induction l with
  | nil => simp [Merkle.tracePrefix,answer]
  | cons j l ih =>
    by_cases h : j = i
    · subst j
      simp [Merkle.tracePrefix,answer]
    · simp [Merkle.tracePrefix,answer,h,Ne.symm h] at ih ⊢
      exact ih

theorem found_trace (w : Tape V) (l : List I) (i : I) (a : V i) :
    answer i (Merkle.tracePrefix w l) = some a ↔ i ∈ l ∧ w i = a := by
  rw [answer_trace]
  split <;> simp_all

end Visible
end RationalSwitch.Wire

