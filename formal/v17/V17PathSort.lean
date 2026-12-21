import V17PathDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-! Canonical lists of labelled positions. A positive count k is
represented by the label k-1. Zero-count positions are omitted. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Path
variable {n m : ℕ}

def order (u v : Step n m) : Prop := v.2 ≤ u.2 ∧ (u.2 = v.2 → u.1 ≤ v.1)

instance : IsTrans (Step n m) order where
  trans i j k := by unfold order; omega

instance : Std.Total (order (n:=n) (m:=m)) where
  total i j := by unfold order; omega

instance : Std.Antisymm (order (n:=n) (m:=m)) where
  antisymm i j := by
    unfold order
    intro h g
    apply Prod.ext <;> omega

theorem strict_sort (s : Finset (Step n m)) :
    (s.sort order).Pairwise before := by
  refine ((s.pairwise_sort order).and (s.sort_nodup order)).imp ?_
  intro a b h
  have ne := h.2
  have ho := h.1
  unfold order at ho
  refine ⟨ho.1,fun he => lt_of_le_of_ne (ho.2 he) ?_⟩
  exact fun eq => ne (Prod.ext eq he)

theorem ordered (k : Fin n → ℕ) (hl : ∀ i, k i ≤ m) :
    ∃ l : List (Step n m), (l.map Prod.fst).Nodup ∧ l.Pairwise before ∧
      (∀ i, i ∈ l.map Prod.fst ↔ 0 < k i) ∧ (∀ x ∈ l, x.2.val + 1 = k x.1) := by
  let s := univ.filter (fun x : Step n m => x.2.val + 1 = k x.1)
  have ok (x : Step n m) : x ∈ s.sort order ↔ x.2.val + 1 = k x.1 := by
    simp [s]
  refine ⟨s.sort order,?_,strict_sort s,?_,fun x => (ok x).mp⟩
  · refine (s.sort_nodup order).map_on ?_
    intro x hx y hy eq
    have a := (ok x).mp hx
    have b := (ok y).mp hy
    exact Prod.ext eq (Fin.ext (Nat.add_right_cancel (a.trans ((congrArg k eq).trans b.symm))))
  · intro i
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← (ok x).mp hx]
      omega
    · intro hi
      have h := hl i
      refine ⟨(i,⟨k i-1,by omega⟩),(ok _).mpr ?_,rfl⟩
      exact Nat.sub_add_cancel hi

end CST2.V17Path
