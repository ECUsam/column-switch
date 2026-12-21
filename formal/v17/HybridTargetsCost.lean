import TreeCount

/-!
Appendix D.3. Only fresh raw inputs other than completed work digests
contribute to the stopping count. The target at one such draw is
determined before the draw. The realized query count, registrations
and keys need not be visible until the execution ends.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridTargetsCost
open ProductAverage
set_option maxHeartbeats 1800000

variable {D Ω X : Type}

/-- Extend a stopped trace to the common budget with empty target sets. -/
def padded {M : ℕ} (T : Fin M → Finset D) (k : ℕ) : Finset D :=
  if h : k < M then T ⟨k,h⟩ else ∅

theorem path_cost {M : ℕ} (T : Fin M → Finset D) (K N U : ℕ) (hm : M ≤ K)
    (cap : ∀ i, (T i).card ≤ i.val + (N + U) + 212990) :
    (∑ k ∈ range K, (padded T k).card) ≤ M.choose 2 + M * (N + U) + M * 212990 := by
  calc
    _ = ∑ k ∈ range M, (padded T k).card := by
      symm
      refine sum_subset (range_mono hm) ?_
      intro i _ h
      rw [mem_range] at h
      simp only [padded,dite_eq_right h,card_empty]
    _ ≤ ∑ k ∈ range M, (k + (N + U + 212990)) := by
      refine sum_le_sum ?_
      intro i h
      rw [padded,dite_eq_left (mem_range.mp h), ← Nat.add_assoc i]
      exact cap _
    _ = _ := by rw [TreeCount.triangular, Nat.mul_add, Nat.add_assoc]

variable [DecidableEq D] [Fintype D] [Nonempty D] [Fintype Ω] [Fintype X]
  (K : ℕ) (m N U : Ω → ℕ) (T : ∀ w, Fin (m w) → Finset D)
  (e : ℕ → Ω ≃ X × D) (bad : Ω → Prop)

theorem count_bad (hm : ∀ w, m w ≤ K)
    (cap : ∀ w i, (T w i).card ≤ i.val + (N w + U w) + 212990)
    (cover : ∀ w, bad w → ∃ i : Fin (m w), (e i.val w).2 ∈ T w i)
    (prior : ∀ k, k < K → ∀ x u v,
      let F := fun w => padded (T w) k
      F ((e k).symm (x,u)) = F ((e k).symm (x,v))) :
    (univ.filter bad).card * Fintype.card D ≤
      ∑ w, ((m w).choose 2 + m w * (N w + U w) + m w * 212990) := by
  let F := fun k w => padded (T w) k
  let hits := fun k => univ.filter (fun w => (e k w).2 ∈ F k w)
  have sub : univ.filter bad ⊆ (range K).biUnion hits := by
    intro w hw
    obtain ⟨i,hi⟩ := cover w (mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨i.val,mem_range.mpr (lt_of_lt_of_le i.isLt (hm w)),
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa only [F,padded,dite_eq_left i.isLt] using hi
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)) ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ k ∈ range K, ∑ w, (F k w).card :=
      sum_le_sum fun k hk => TreeCount.draw_count (e k) (F k) (prior k (mem_range.mp hk))
    _ = ∑ w, ∑ k ∈ range K, (F k w).card := sum_comm
    _ ≤ _ := sum_le_sum fun w _ => path_cost (T w) K (N w) (U w) (hm w) (cap w)

/-- Uniform finite probability. Each bound inside the sum is evaluated
on its own execution, including any prefix that terminates early. -/
theorem expected (hm : ∀ w, m w ≤ K)
    (cap : ∀ w i, (T w i).card ≤ i.val + (N w + U w) + 212990)
    (cover : ∀ w, bad w → ∃ i : Fin (m w), (e i.val w).2 ∈ T w i)
    (prior : ∀ k, k < K → ∀ x u v,
      let F := fun w => padded (T w) k
      F ((e k).symm (x,u)) = F ((e k).symm (x,v))) :
    prob bad ≤ (∑ w,
      (((m w).choose 2 + m w * (N w + U w) + m w * 212990 : ℕ) : ℚ) / Fintype.card D)
        / Fintype.card Ω := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [← Nat.cast_mul, ← Nat.cast_sum]
  exact Nat.cast_le.mpr (count_bad K m N U T e bad hm cap cover prior)

end CST2.HybridTargetsCost
#print axioms CST2.HybridTargetsCost.path_cost
#print axioms CST2.HybridTargetsCost.count_bad
#print axioms CST2.HybridTargetsCost.expected