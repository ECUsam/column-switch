import ProductAverage
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order

/-! Appendix B.2, deterministic registration. The log lists distinct tree
inputs in their order of first query. A specification identifies the tree.
A wrapper has empty address, and descendants store path bits in reverse
order. The first bit after the wrapper selects its single child. Only paths
supplied by the verifier are needed, so allowing either bit is harmless.
A registration time counts earlier tree inputs, with M+1 for an unseen root.
A canonical leaf decoder returns none on every inadmissible payload. -/
open Finset
namespace CST2.TreeFreeze

abbrev Address (S : Type) := S × List Bool

structure Entry (S B D : Type) where
  addr : Address S
  body : B
  out : D

variable {S B D V : Type} {M : ℕ}

def child (a : Address S) (x : Bool) : Address S := (a.1, x :: a.2)

variable (L : Fin M → Entry S B D) (slot : B → Bool → D) (birth : S → D → ℕ)

/-- Authentication walks down from a specified digest through the log. -/
def Path (n : ℕ) (a : Address S) (h : D) : List Bool → B → Prop
  | [], b => ∃ i : Fin M, i.val < n ∧ (L i).addr = a ∧ (L i).out = h ∧ (L i).body = b
  | x :: xs, b => ∃ i : Fin M, i.val < n ∧ (L i).addr = a ∧ (L i).out = h ∧
      Path n (child a x) (slot (L i).body x) xs b

/-- Each disjunct refers only to two distinct first queries or to a
registration preceding the wrapper query. Repeated queries use one index. -/
def Bad : Prop :=
  (∃ j i : Fin M, j < i ∧ (L i).addr = (L j).addr ∧ (L i).out = (L j).out) ∨
  (∃ j i : Fin M, ∃ x, j < i ∧ (L i).addr = child (L j).addr x ∧
    (L i).out = slot (L j).body x) ∨
  (∃ i : Fin M, (L i).addr.2 = [] ∧ birth (L i).addr.1 (L i).out ≤ i.val)

theorem unique (ok : ¬ Bad L slot birth) {i j : Fin M}
    (ha : (L i).addr = (L j).addr) (hh : (L i).out = (L j).out) : i = j := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ok (.inl ⟨i,j,lt,ha.symm,hh.symm⟩)
  · exact ok (.inl ⟨j,i,gt,ha,hh⟩)

theorem child_before_parent (ok : ¬ Bad L slot birth) {i j : Fin M} {x : Bool}
    (ha : (L i).addr = child (L j).addr x)
    (hh : (L i).out = slot (L j).body x) : i ≤ j :=
  le_of_not_gt fun h => ok (.inr (.inl ⟨j,i,x,h,ha,hh⟩))

theorem before (ok : ¬ Bad L slot birth) {s : S} {h : D} (i : Fin M)
    (ha : (L i).addr = (s, [])) (hh : (L i).out = h) : i.val < birth s h := by
  by_contra! hg
  refine ok (.inr (.inr ⟨i,?_,?_⟩))
  · rw [ha]
  · rw [ha,hh]
    exact hg

variable [DecidableEq S] [DecidableEq D]

/-- A finite search for the earliest available matching input. -/
def lookup (n : ℕ) (a : Address S) (h : D) : Option B :=
  let c := univ.filter (fun i : Fin M =>
    i.val < n ∧ (L i).addr = a ∧ (L i).out = h)
  if hc : c.Nonempty then some (L (c.min' hc)).body else none

def readPath (n : ℕ) (a : Address S) (h : D) : List Bool → Option B
  | [] => lookup L n a h
  | x :: xs => (lookup L n a h).bind fun b =>
      readPath n (child a x) (slot b x) xs

def frozen (decode : B → Option V) (s : S) (root : D) (route : List Bool) : Option V :=
  (readPath L slot (birth s root) (s,[]) root route).bind decode

theorem lookup_eq (ok : ¬ Bad L slot birth) {n : ℕ} {a : Address S} {h : D}
    (i : Fin M) (lt : i.val < n) (ha : (L i).addr = a) (hh : (L i).out = h) :
    lookup L n a h = some (L i).body := by
  let c := univ.filter (fun j : Fin M =>
    j.val < n ∧ (L j).addr = a ∧ (L j).out = h)
  have hi : i ∈ c := mem_filter.mpr ⟨mem_univ _,lt,ha,hh⟩
  have hc : c.Nonempty := ⟨i,hi⟩
  have hj := (mem_filter.mp (min'_mem c hc)).2
  have e : c.min' hc = i :=
    unique L slot birth ok (hj.2.1.trans ha.symm) (hj.2.2.trans hh.symm)
  unfold lookup
  dsimp only
  rw [dite_eq_left hc,e]

/-- Trace the accepted path. The first input is already visible, and
every child must have been queried no later than its parent. -/
theorem trace (ok : ¬ Bad L slot birth) (n : ℕ) (a : Address S) (h : D)
    (route : List Bool) (b : B) (auth : Path L slot M a h route b)
    (start : ∀ i : Fin M, (L i).addr = a → (L i).out = h → i.val < n) :
    readPath L slot n a h route = some b := by
  induction route generalizing a h with
  | nil =>
    rw [Path] at auth
    obtain ⟨i,_,ha,hh,hb⟩ := auth
    rw [readPath,lookup_eq L slot birth ok i (start i ha hh) ha hh,hb]
  | cons x xs ih =>
    rw [Path] at auth
    obtain ⟨i,_,ha,hh,rest⟩ := auth
    have lt := start i ha hh
    rw [readPath,lookup_eq L slot birth ok i lt ha hh]
    apply ih _ _ rest
    intro j hj hj'
    rw [← ha] at hj
    have le : j ≤ i := child_before_parent L slot birth ok hj hj'
    exact lt_of_le_of_lt (show j.val ≤ i.val from le) lt

/-- If an accepted opening decodes to v, the extractor recovers v using
only the registered log prefix or one of the three tree events has occurred. -/
theorem freeze (decode : B → Option V) (s : S) (root : D) (route : List Bool)
    (b : B) (v : V) (auth : Path L slot M (s,[]) root route b)
    (canon : decode b = some v) :
    frozen L slot birth decode s root route = some v ∨ Bad L slot birth := by
  by_cases bad : Bad L slot birth
  · exact .inr bad
  left
  unfold frozen
  rw [trace L slot birth bad _ _ _ _ b auth (before L slot birth bad)]
  exact canon

end CST2.TreeFreeze
#print axioms CST2.TreeFreeze.unique
#print axioms CST2.TreeFreeze.child_before_parent
#print axioms CST2.TreeFreeze.before
#print axioms CST2.TreeFreeze.lookup_eq
#print axioms CST2.TreeFreeze.trace
#print axioms CST2.TreeFreeze.freeze
