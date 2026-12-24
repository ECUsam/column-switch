import GateLaw
import ComposeGated
import JointProgram

/-! Chronological first reads. A log may interleave all query types,
contain cache hits or end abruptly at any finite budget. -/
noncomputable section
open Finset
namespace RationalSwitch.Journal
open Compose

variable {I H R : Type} {A : I → Type}

def calls (p : Joint.Program A H R) (w : Tape A) : List I :=
  match p with
  | .done _ => []
  | .ask j _ next => j :: calls (next (w j)) w

variable [DecidableEq I]

def earlier (l : List I) (i : I) := l.takeWhile (fun j => j != i)

theorem first_iff (l : List I) (i j : I) :
    j ∈ earlier l i ↔ l.idxOf j < l.idxOf i := by
  induction l with
  | nil => simp [earlier]
  | cons a l ih =>
    by_cases ha : a = i
    · subst a
      simp [earlier]
    by_cases hj : a = j
    · subst a
      simp [earlier, ha]
    simp [earlier, ha, hj, Ne.symm hj] at ih ⊢
    exact ih

theorem first_seen {l : List I} {i j : I} (e : j ∈ earlier l i) : j ∈ l := by
  exact List.idxOf_lt_length_iff.mp (((first_iff _ _ _).mp e).trans_le List.idxOf_le_length)

theorem before_ne {l : List I} {i j : I} (e : j ∈ earlier l i) : j ≠ i := by
  rintro rfl
  exact lt_irrefl _ ((first_iff _ _ _).mp e)

theorem order {l : List I} {i j : I} (mem : j ∈ l) (hne : i ≠ j)
    (h : i ∉ earlier l j) : j ∈ earlier l i := by
  induction l with
  | nil => simp at mem
  | cons k l ih =>
    by_cases hk : k = j
    · subst k
      simp [earlier, Ne.symm hne]
    have hk' : k ≠ i := by
      rintro rfl
      simp [earlier, hk] at h
    simp [earlier, hk, hk', Ne.symm hk, Ne.symm hk'] at h mem ⊢
    exact ih mem h

theorem nested {l : List I} {i j : I} (e : j ∈ earlier l i) :
    earlier (earlier l i) j = earlier l j := by
  induction l with
  | nil => simp [earlier] at e
  | cons k l ih =>
    by_cases hi : k = i
    · subst k
      simp [earlier] at e
    by_cases hj : k = j
    · subst k
      simp [earlier, hi]
    simp [earlier, hi, hj, Ne.symm hj] at e ⊢
    exact ih e

theorem adaptive (p : Joint.Program A H R) (w : Tape A) (i : I) (a : A i) :
    earlier (calls p (Function.update w i a)) i = earlier (calls p w) i ∧
    (i ∈ calls p (Function.update w i a) ↔ i ∈ calls p w) := by
  induction p with
  | done => simp [calls]
  | ask j _ next ih =>
    by_cases h : j = i
    · subst j
      simp [calls, earlier]
    simpa [calls, earlier, h, Ne.symm h] using ih (w j)

end RationalSwitch.Journal
