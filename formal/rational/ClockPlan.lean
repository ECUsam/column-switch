import PrefixJournal
import JournalCut

/-! One source language for bounded interaction. An ordinary read can
depend on the visible label of that address. A permutation continuation
sees the response to its forward or inverse request. Cached lookups use
the old graph and allocate no new address. Each node carries the current
result so that a cutoff retains all completed work. -/
noncomputable section
open scoped Classical
open Finset
namespace RationalSwitch.Clock
open Compose Joint Prefix
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
variable {I R T : Type} {A S V : I → Type} [DecidableEq I]

inductive Plan (S : I → Type) (R : Type)
  | done (r : R)
  | read (r : R) (i : I) (next : S i → Plan S R)
  | query (r : R) (i : I) (back : Bool) (x : Point) (next : Option (S i) → Point → Plan S R)

structure State (I : Type) where
  seen : Finset I
  graph : Graph

def start (I : Type) : State I := ⟨∅, []⟩

def visit (s : State I) (i : I) : State I := ⟨insert i s.seen, s.graph⟩
def edge (s : State I) (i : I) (back : Bool) (x y : Point) : State I :=
  ⟨insert i s.seen, direction back (x,y) :: s.graph⟩

variable (spec : Journal.Layout A) (t : ℚ) (s : State I) (i : I)

def payable :=
  ((spec.code i).isWork → spec.prefix i ∈ s.seen) ∧ ((insert i s.seen).card : ℚ) ≤ t

def ordinary := ¬ (spec.code i).isPerm ∧ payable spec t s i

def legal (back : Bool) (x : Point) :=
  (spec.code i).isPerm ∧ i ∉ s.seen ∧ payable spec t s i ∧
    ((spec.code i).isKey → back = false ∧ charged s.graph back x)

def ordered (s : State I) := s.graph.length ≤ s.seen.card

theorem small {back : Bool} {x : Point} (h : legal spec t s i back x)
    (ord : ordered s) (hi : t ≤ 2^128) : s.graph.length < 2^128 := by
  have lt := h.2.2.1.2.trans hi
  rw [card_insert_of_notMem h.2.1] at lt
  have b : s.seen.card + 1 ≤ (2:ℕ)^128 := by exact_mod_cast lt
  exact lt_of_le_of_lt ord (Nat.lt_of_succ_le b)

theorem visit_ordered (h : ordered s) : ordered (visit s i) :=
  h.trans (card_le_card (subset_insert _ _))

theorem edge_ordered (back : Bool) (x y : Point) (h : ordered s) (fresh : i ∉ s.seen) :
    ordered (edge s i back x y) := by
  simp only [ordered, edge, List.length_cons, card_insert_of_notMem fresh]
  exact Nat.succ_le_succ h

def sample (g : Graph) (back : Bool) (x : Point) (a : Seed) :=
  if charged g back x then draw (available g back) (blocked g) a
  else spare (available g back) a

theorem sample_rate (g : Graph) (back : Bool) (x : Point) (a : Seed)
    (ok : charged g back x) : (sample g back x a).1 = a.1 := by
  rw [sample, ite_eq_left ok]
  rfl

def chosen (spec : Journal.Layout A) (seen : Finset I) : I → Prop :=
  fun j => (spec.code j).isPerm ∧ j ∉ seen

theorem chosen_cons (l : List I) :
    firstCalls (chosen spec s.seen) (i :: l) =
      if chosen spec s.seen i then i :: firstCalls (chosen spec (insert i s.seen)) l
      else firstCalls (chosen spec (insert i s.seen)) l := by
  have e : (fun j => chosen spec s.seen j ∧ j ≠ i) = chosen spec (insert i s.seen) := by
    funext j
    apply propext
    simp only [chosen, mem_insert]
    tauto
  rw [firstCalls, e]

omit [DecidableEq I] in
theorem chosen_empty (l : List I) :
    firstCalls (chosen spec ∅) l = firstCalls (fun i => (spec.code i).isPerm) l := by
  have e : chosen spec ∅ = fun j => (spec.code j).isPerm := by
    funext j
    simp [chosen]
  rw [e]

end RationalSwitch.Clock

