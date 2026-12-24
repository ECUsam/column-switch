import PrefixReplay
import JournalBase

/-! A mixed, adaptive journal determines the ordinal of each fresh
permutation address. The order here retains the first occurrence,
including key, gate and post queries, irrespective of later cache hits. -/
noncomputable section
open Finset
open scoped Classical
namespace RationalSwitch.Prefix
open Compose

variable {I H R : Type} {A : I → Type}

def firstCalls (P : I → Prop) : List I → List I
  | [] => []
  | i :: rest =>
    let others := firstCalls (fun j => P j ∧ j ≠ i) rest
    if P i then i :: others else others

theorem mem_firstCalls (P : I → Prop) (l : List I) (j : I) :
    j ∈ firstCalls P l ↔ j ∈ l ∧ P j := by
  induction l generalizing P with
  | nil => simp [firstCalls]
  | cons i l ih =>
    by_cases e : j = i
    · subst j
      by_cases h : P i <;> simp [firstCalls, h, ih]
    by_cases h : P i <;> simp [firstCalls, h, ih, e]

variable [DecidableEq I]

theorem ordered_firstCalls (P : I → Prop) (l : List I) (f : I → ℕ)
    (ord : ∀ i j, P i → P j → l.idxOf i < l.idxOf j → f i < f j) :
    (firstCalls P l).Pairwise (fun i j => f i < f j) := by
  induction l generalizing P with
  | nil => simp [firstCalls]
  | cons i l ih =>
    have tail := ih (fun j => P j ∧ j ≠ i) (by
      intro a b ha hb he
      apply ord _ _ ha.1 hb.1
      simp [Ne.symm ha.2, Ne.symm hb.2, he])
    rw [firstCalls]
    split
    · rename_i h
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro j hj
      have hj' := (mem_firstCalls _ _ _).mp hj
      exact ord _ _ h hj'.2.1 (by simp [Ne.symm hj'.2.2])
    · exact tail

theorem fits_ordered (h : History I) (l : List I) (past : Finset I)
    (partition : h.perm = past ∪ l.toFinset)
    (older : ∀ j ∈ past, ∀ i ∈ l, h.clock j < h.clock i)
    (sorted : l.Pairwise (fun i j => h.clock i < h.clock j)) :
    Fits h past.card l := by
  induction l generalizing past with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have old (j) (hj : j ∈ past) := older j hj i (by simp)
    have fresh : i ∉ past := fun hi => lt_irrefl _ (old i hi)
    have mem : i ∈ h.perm := by rw [partition]; simp
    have before : h.perm.filter (fun j => h.clock j < h.clock i) = past := by
      ext j
      constructor
      · intro hj
        obtain ⟨m,lt⟩ := mem_filter.mp hj
        rw [partition] at m
        rcases mem_union.mp m with m|m
        · exact m
        rcases List.mem_cons.mp (List.mem_toFinset.mp m) with rfl|m
        · exact (lt_irrefl _ lt).elim
        · exact (lt_asymm lt (first _ m)).elim
      · intro hj
        exact mem_filter.mpr ⟨partition.symm ▸ mem_union_left _ hj,old j hj⟩
    refine ⟨mem,?_,?_⟩
    · rw [History.earlier, ← sum_filter, before]
      simp
    · rw [← card_insert_of_notMem fresh]
      apply ih (insert i past) _ _ rest
      · rw [partition,List.toFinset_cons, union_insert,insert_union]
      · intro j hj a ha
        rcases mem_insert.mp hj with rfl|hj
        · exact first _ ha
        · exact older _ hj _ (List.mem_cons_of_mem _ ha)

def freshList (s : Journal.Layout A) (p : Joint.Program A H R) (w : Tape A) : List I :=
  firstCalls (fun i => (s.code i).isPerm) (Journal.calls p w)

theorem fits_journal (s : Journal.Layout A) (p : Joint.Program A H R) (w : Tape A) :
    Fits (Journal.log s p w) 0 (freshList s p w) := by
  refine fits_ordered _ _ ∅ ?_ ?_ ?_
  · ext i
    simp [Journal.log, Journal.book, freshList, mem_firstCalls]
  · simp
  · exact ordered_firstCalls _ _ _ (fun _ _ _ _ lt => lt)

end RationalSwitch.Prefix
