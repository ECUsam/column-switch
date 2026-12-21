import TreeFreeze

/-! Replay a successful deterministic lookup as an actual path of log
entries. The bound may be the registration prefix, the whole log, or
any cutoff containing every inspected index. -/
open Finset
namespace CST2.HeadFrozenPath
open TreeFreeze
set_option maxHeartbeats 1900000

variable {S B D : Type} [DecidableEq S] [DecidableEq D] {M n k : ℕ}
    (log : Fin M → Entry S B D)

theorem found {a : Address S} {d : D} {u : B}
    (h : lookup log n a d = some u) :
    ∃ i : Fin M, i.val < n ∧ (log i).addr = a ∧ (log i).out = d ∧ (log i).body = u := by
  let c := univ.filter (fun i : Fin M => i.val < n ∧ (log i).addr = a ∧ (log i).out = d)
  unfold lookup at h
  dsimp only at h
  by_cases hc : c.Nonempty
  · rw [dite_eq_left hc] at h
    obtain ⟨lt,ha,hd⟩ := (mem_filter.mp (min'_mem c hc)).2
    exact ⟨_,lt,ha,hd,Option.some.inj h⟩
  · rw [dite_eq_right hc] at h
    contradiction

theorem replay (slot : B → Bool → D) (inside : ∀ i : Fin M, i.val < n → i.val < k)
    (a : Address S) (d : D) (p : List Bool) (u : B)
    (h : readPath log slot n a d p = some u) :
    Path log slot k a d p u := by
  induction p generalizing a d with
  | nil =>
    rw [readPath] at h
    obtain ⟨i,lt,ha,hd,hu⟩ := found log h
    rw [Path]
    exact ⟨i,inside i lt,ha,hd,hu⟩
  | cons x xs ih =>
    rw [readPath] at h
    cases e : lookup log n a d with
    | none => rw [e] at h; contradiction
    | some v =>
      rw [e] at h
      obtain ⟨i,lt,ha,hd,hu⟩ := found log e
      rw [Path]
      refine ⟨i,inside i lt,ha,hd,?_⟩
      rw [hu]
      exact ih _ _ h

end CST2.HeadFrozenPath
#print axioms CST2.HeadFrozenPath.found
#print axioms CST2.HeadFrozenPath.replay
