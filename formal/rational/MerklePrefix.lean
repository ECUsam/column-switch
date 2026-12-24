import JournalBase

/-! Reconstruct exactly the prefix of the raw log. The annotation is
computed by stepping the original adaptive program, not by consulting
future answers or a putative first-use frame. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle

open Journal Joint Compose
variable {I H R : Type} {A : I → Type}

def tracePrefix (w : Tape A) (l : List I) : List (Sigma A) :=
  l.map fun j => ⟨j,w j⟩

def annotate (p : Program A H R) (xs : List (Sigma A)) : Program A (List (Sigma A)) R :=
  match p with
  | .done v => .done v
  | .ask i _ next => .ask i xs (fun a => annotate (next a) (xs ++ [⟨i,a⟩]))

theorem same (p : Program A H R) (xs : List (Sigma A)) (w : Tape A) :
    (annotate p xs).run w = p.run w ∧ calls (annotate p xs) w = calls p w := by
  induction p generalizing xs with
  | done => exact ⟨rfl,rfl⟩
  | ask i h next ih =>
    simp only [annotate, Program.run, calls, (ih (w i) (xs ++ [⟨i,w i⟩])).1,
      (ih (w i) (xs ++ [⟨i,w i⟩])).2, and_self]

variable [DecidableEq I]

theorem before (p : Program A H R) (w : Tape A) (i : I) (xs : List (Sigma A)) :
    (annotate p xs).first w i =
      if i ∈ calls p w then some (xs ++ tracePrefix w (earlier (calls p w) i)) else none := by
  induction p generalizing xs with
  | done => simp [annotate, Program.first, calls]
  | ask j h next ih =>
    by_cases he : j = i
    · subst j
      simp [annotate, Program.first, calls, earlier, tracePrefix]
    · rw [annotate, Program.first, ite_eq_right he, ih]
      simp [calls, earlier, he, Ne.symm he, tracePrefix]

theorem prefix_keys (w : Tape A) (l : List I) :
    ((tracePrefix w l).map Sigma.fst).toFinset = l.toFinset := by
  simp [tracePrefix, Function.comp_def]

end RationalSwitch.Merkle
