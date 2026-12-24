import ClockPlan
import ClockBank
import ClockSwap

/-! Three interpretations of one adaptive request tree. The physical
program reads full labels. The survey only visits fresh permutation
edges. The public policy sees shared coins and permutation outputs.
The latter has no access to the seed pool or the unused clock cells. -/
noncomputable section
open scoped Classical
open Finset
namespace RationalSwitch.Clock
open Compose Joint Prefix
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
variable {I R T : Type} {A S V : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} (ch : Channels spec S V) (t : ℚ)


def Plan.current : Plan S R → R
  | .done r | .read r .. | .query r .. => r

def physical : Plan V R → State I → Program A Unit R
  | .done r, _ => .done r
  | .read r i next, s =>
    if ordinary spec t s i then
      .ask i () fun a => physical (next (ch.see i (ch.unpack i a).1 0)) (visit s i)
    else .done r
  | .query r i b x next, s =>
    if hf : freeQuery (edges s.graph b) x then
      if legal spec t s i b x then
        .ask i () fun a =>
          let y := sample s.graph b x (ch.unpack i a).2.1
          physical (next (some (ch.see i (ch.unpack i a).1 y.1)) y) (edge s i b x y)
      else .done r
    else physical (next none (cached hf)) s

variable (shared : ∀ i, S i)

def survey :
    Plan V R → State I → Survey I
  | .done _, _ => .done ()
  | .read _ i next, s =>
    if ordinary spec t s i then survey (next (ch.see i (shared i) 0)) (visit s i)
    else .done ()
  | .query _ i b x next, s =>
    if hf : freeQuery (edges s.graph b) x then
      if legal spec t s i b x then
        .ask i () fun a =>
          let y := sample s.graph b x a
          survey (next (some (ch.see i (shared i) y.1)) y) (edge s i b x y)
      else .done ()
    else survey (next none (cached hf)) s

variable (finish : List (Sigma V) → R → T)

def publicRun : Plan V R → State I → List (Sigma V) → Policy I T
  | .done r, _, xs => .done (finish xs r)
  | .read r i next, s, xs =>
    if ordinary spec t s i then
      publicRun (next (ch.see i (shared i) 0)) (visit s i) (xs ++ [⟨i, ch.see i (shared i) 0⟩])
    else .done (finish xs r)
  | .query r i b x next, s, xs =>
    if hf : freeQuery (edges s.graph b) x then
      if legal spec t s i b x then
        .ask i b x fun y => publicRun (next (some (ch.see i (shared i) y.1)) y) (edge s i b x y)
          (xs ++ [⟨i, ch.see i (shared i) y.1⟩])
      else .done (finish xs r)
    else publicRun (next none (cached hf)) s xs

def used (spec : Journal.Layout A) (s : State I) :=
  s.seen.filter fun i => (spec.code i).isPerm

theorem used_read {s : State I} {i : I} (ok : ordinary spec t s i) :
    used spec (visit s i) = used spec s := by
  ext j
  by_cases h : j = i
  · subst j
    simp [used,ok.1]
  · simp [used,visit,h]

theorem used_query {s : State I} {i : I} {b : Bool} {x : Point}
    (ok : legal spec t s i b x) (y : Point) :
    used spec (edge s i b x y) = insert i (used spec s) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [used,edge,ok.1]
  · simp [used,edge,h]

abbrev Shared (S : I → Type) := (∀ i, S i) × (I → Seed)

def shuffle (q : Plan V R) (z : ∀ i, S i) :=
  pack (survey ch t z q (start I)) (used spec (start I)) 0

def split (q : Plan V R) : Tape A ≃ Shared S × Coins where
  toFun w :=
    let x := ch.pool w
    let o := shuffle ch t q x.1 x.2
    ((x.1, o.1), o.2)
  invFun y := ch.pool.symm (y.1.1, (shuffle ch t q y.1.1).symm (y.1.2, y.2))
  left_inv w := by simp
  right_inv y := by simp

def strategy (q : Plan V R) (z : Shared S) := publicRun ch t z.1 finish q (start I) []

end RationalSwitch.Clock

