import TreeSlots
import Mathlib.Data.Finset.Sum
import Mathlib.Data.List.Duplicate

/-! A bounded tree procedure. Each live state emits registrations,
then chooses a fresh input or stops. Only the response to that input
enters the transition. The final state may still emit registrations.
Each emitted row carries its source, a first-use position or an
external unit. The source is erased in the transcript. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TreeProgram
open TreeMachine TreeFreeze
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800

structure Plan (X H S B D : Type) (t : ℕ) where
  init : X → H
  ask : H → Option (Address S × B)
  next : H → D → H
  emit : H → List ((Fin t ⊕ ℕ) × Row S D)

variable {X H S B D : Type} {t : ℕ} (A : Plan X H S B D t)

def state : ∀ k, X × (Fin k → D) → Option H
  | 0, w => some (A.init w.1)
  | k+1, w =>
    let prev := state k (w.1, fun i => w.2 i.castSucc)
    if (prev.bind A.ask).isSome then prev.map (fun h => A.next h (w.2 (Fin.last k)))
    else none

def query (k : ℕ) (w : X × (Fin k → D)) : Option (Address S × B) :=
  (state A k w).bind A.ask

def batch (k : ℕ) (w : X × (Fin k → D)) : List ((Fin t ⊕ ℕ) × Row S D) :=
  (state A k w).elim [] A.emit

variable (w : Tape X D t)

theorem stopped {k : ℕ} (h : ¬(query A k (past w k)).isSome) :
    state A (k+1) (past w (k+1)) = none := by
  rw [state]
  exact ite_eq_right h

theorem still {k j : ℕ} (h : ¬(query A k (past w k)).isSome) (le : k ≤ j) :
    ¬(query A j (past w j)).isSome := by
  induction le with
  | refl => exact h
  | step _ ih => simp [query,stopped A w ih]

def limit (k : ℕ) : Prop := k = t ∨ ¬(query A k (past w k)).isSome

theorem exists_limit : ∃ k, limit A w k := ⟨t,Or.inl rfl⟩

def count : ℕ := Nat.find (exists_limit A w)

theorem cap : count A w ≤ t := Nat.find_min' (exists_limit A w) (.inl rfl)

theorem active (k : ℕ) (hk : k < t) :
    k < count A w ↔ (query A k (past w k)).isSome := by
  constructor
  · intro h
    by_contra hn
    exact Nat.find_min (exists_limit A w) h (.inr hn)
  · intro h
    by_contra hn
    have hl : count A w ≤ k := not_lt.mp hn
    have lim : limit A w (count A w) := Nat.find_spec (exists_limit A w)
    rcases lim with he | he
    · omega
    · exact still A w he hl h

def machine : Machine X S B D t where
  ask := query A
  emit := fun k x => (batch A k x).map Prod.snd
  m := count A
  cap := cap A
  active := active A

def tags : List (Fin t ⊕ ℕ) :=
  (List.range (count A w + 1)).flatMap fun k => (batch A k (past w k)).map Prod.fst

theorem rows_length : (rows (machine A) w).length = (tags A w).length := by
  simp only [rows,tags,machine,List.length_flatMap,List.map_map,Function.comp_def,
    List.length_map]

structure Source (keys : Finset (Fin t)) (U : ℕ) : Prop where
  unique : (tags A w).Nodup
  key : ∀ i, Sum.inl i ∈ tags A w → i ∈ keys
  extra : ∀ j, Sum.inr j ∈ tags A w → j < U

theorem bound {keys : Finset (Fin t)} {U : ℕ} (h : Source A w keys U) :
    (rows (machine A) w).length ≤ keys.card + U := by
  have sub : (tags A w).toFinset ⊆ keys.disjSum (range U) := by
    intro i hi
    have mem := List.mem_toFinset.mp hi
    cases i with
    | inl i => exact inl_mem_disjSum.mpr (h.key i mem)
    | inr j => exact inr_mem_disjSum.mpr (mem_range.mpr (h.extra j mem))
  rw [rows_length,← List.toFinset_card_of_nodup h.unique]
  simpa only [card_disjSum,card_range] using card_le_card sub

end CST2.TreeProgram
#print axioms CST2.TreeProgram.stopped
#print axioms CST2.TreeProgram.still
#print axioms CST2.TreeProgram.exists_limit
#print axioms CST2.TreeProgram.cap
#print axioms CST2.TreeProgram.active
#print axioms CST2.TreeProgram.rows_length
#print axioms CST2.TreeProgram.bound
