import V17IndexSum
import V17Load

/-! Projected-load failure is covered by a disjunction indexed by
the number of message labels in a collision witness. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Index
open V16Lists V17Load ProductAverage
set_option maxHeartbeats 2000000

variable {B M H : Type} [Fintype B] [Nonempty B]

omit [Nonempty B] in
theorem union (s : Finset ℕ) (f : B → Prop) (P : ℕ → B → Prop)
    (cover : ∀ w, f w → ∃ i ∈ s, P i w) :
    prob f ≤ ∑ i ∈ s, prob (P i) := by
  let E (i : ℕ) := univ.filter (P i)
  have hs : univ.filter f ⊆ s.biUnion E := by
    intro w hw
    obtain ⟨i,hi,h⟩ := cover w (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  simp only [prob,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)

theorem all {a : Sheet} (ha : Ready a) (A : B → Fin a.n → M → H) (f : Fixed a A) :
    prob (fun w => ¬ V16Lists.projected a (A w)) ≤ 1/2^164 := by
  refine (union (range (J a - 1)) _ (fun i => bad a A (i+1)) ?_).trans
    ((sum_le_sum ?_).trans (series _))
  · intro w hw
    by_contra hn
    apply hw
    apply V17Load.projected a (A w) ha.truncation.2.1.le
    intro R hr hj
    by_contra! hy
    refine hn ⟨R.card-2,mem_range.mpr (by omega),R,by omega,?_⟩
    rw [show R.card - 2 + 1 = R.card - 1 by omega]
    exact hy
  · intro i hi
    have hh := mem_range.mp hi
    exact size A ha f (Nat.succ_pos _) (by omega)

end CST2.V17Index
