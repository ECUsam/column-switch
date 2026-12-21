import TreeProgram
import Mathlib.Data.List.Nodup

/-! Certify registration sources using a local spent-set invariant.
There is no cross-history comparison. The final emission is included
even when the procedure stops without consuming a further digest. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TreeSpent
open TreeMachine TreeProgram
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800

variable {X H S B D : Type} {t : ℕ} (A : Plan X H S B D t)

def marks (h : H) : List (Fin t ⊕ ℕ) := (A.emit h).map Prod.fst

structure Book where
  spent : H → Finset (Fin t ⊕ ℕ)
  once : ∀ h, (marks A h).Nodup
  fresh : ∀ h i, i ∈ marks A h → i ∉ spent h
  keep : ∀ h d, (A.ask h).isSome → spent h ∪ (marks A h).toFinset ⊆ spent (A.next h d)

variable (b : Book A) (w : Tape X D t)

def prior (k : ℕ) : List (Fin t ⊕ ℕ) :=
  (List.range k).flatMap fun j => (batch A j (past w j)).map Prod.fst

theorem prior_step (k : ℕ) :
    prior A w (k+1) = prior A w k ++ (batch A k (past w k)).map Prod.fst := by
  simp [prior,List.range_succ]

theorem advance (k : ℕ) :
    state A (k+1) (past w (k+1)) =
      if (query A k (past w k)).isSome then
        (state A k (past w k)).map (fun h => A.next h ((past w (k+1)).2 (Fin.last k)))
      else none := by
  rw [state]
  rfl

include b in
theorem invariant (k : ℕ) :
    (prior A w k).Nodup ∧ ∀ h, state A k (past w k) = some h →
      ∀ i ∈ prior A w k, i ∈ b.spent h := by
  induction k with
  | zero => simp [prior]
  | succ k ih =>
    rw [prior_step,advance]
    cases he : state A k (past w k) with
    | none => simpa [batch,query,he] using ih.1
    | some h =>
      have em : (batch A k (past w k)).map Prod.fst = marks A h := by
        simp [batch,he,marks]
      rw [em]
      constructor
      · apply List.nodup_append'.mpr
        refine ⟨ih.1,b.once h,?_⟩
        intro i hi hm
        exact b.fresh h i hm (ih.2 h he i hi)
      · intro h' e i hi
        by_cases hq : (query A k (past w k)).isSome
        · rw [ite_eq_left hq,Option.map_some,Option.some.injEq] at e
          subst h'
          have a : (A.ask h).isSome := by simpa [query,he] using hq
          apply b.keep h _ a
          rcases List.mem_append.mp hi with h1 | h2
          · exact mem_union_left _ (ih.2 h he i h1)
          · exact mem_union_right _ (List.mem_toFinset.mpr h2)
        · simp [hq] at e

variable {keys : Finset (Fin t)} {U : ℕ}

def Allowed (keys : Finset (Fin t)) (U : ℕ) : Prop :=
  ∀ k ≤ count A w, ∀ h, state A k (past w k) = some h →
    ∀ i ∈ marks A h, i ∈ keys.disjSum (range U)

include b in
theorem from_units (h : ∀ i ∈ tags A w, i ∈ keys.disjSum (range U)) :
    Source A w keys U where
  unique := (invariant A b w (count A w + 1)).1
  key := fun i hi => inl_mem_disjSum.mp (h (.inl i) hi)
  extra := fun j hj => mem_range.mp (inr_mem_disjSum.mp (h (.inr j) hj))

include b in
theorem source (h : Allowed A w keys U) : Source A w keys U := by
  apply from_units A b w
  intro i hi
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hi
  cases he : state A k (past w k) with
  | none => simp [batch,he] at hm
  | some x =>
    exact h k (Nat.le_of_lt_succ (List.mem_range.mp hk)) x he i
      (by simpa [batch,he,marks] using hm)

theorem terminal : ∃ h, state A (count A w) (past w (count A w)) = some h := by
  cases he : count A w with
  | zero => exact ⟨A.init w.1.1,rfl⟩
  | succ k =>
    have cap' := cap A w
    have live := (active A w k (by omega)).mp (by omega)
    rw [advance,ite_eq_left live]
    cases hs : state A k (past w k) with
    | none => simp [query,hs] at live
    | some x => exact ⟨_,rfl⟩

def Closed (keys : Finset (Fin t)) (U : ℕ) : Prop :=
  ∀ h, state A (count A w) (past w (count A w)) = some h →
    b.spent h ∪ (marks A h).toFinset ⊆ keys.disjSum (range U)

theorem close (h : Closed A b w keys U) : Source A w keys U := by
  obtain ⟨x,hx⟩ := terminal A w
  apply from_units A b w
  intro i hi
  apply h x hx
  change i ∈ prior A w (count A w + 1) at hi
  rw [prior_step] at hi
  rcases List.mem_append.mp hi with old | new
  · exact mem_union_left _ ((invariant A b w (count A w)).2 x hx i old)
  · apply mem_union_right
    apply List.mem_toFinset.mpr
    simpa [batch,hx,marks] using new

end CST2.TreeSpent
#print axioms CST2.TreeSpent.prior_step
#print axioms CST2.TreeSpent.advance
#print axioms CST2.TreeSpent.invariant
#print axioms CST2.TreeSpent.from_units
#print axioms CST2.TreeSpent.source
#print axioms CST2.TreeSpent.terminal
#print axioms CST2.TreeSpent.close
