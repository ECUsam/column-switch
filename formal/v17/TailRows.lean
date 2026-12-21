import TailScore

/-! Construct the profiles from row classes. A line has at most one
hit off the constant rows. In a plane, a rank-one hit class has fewer
than b hits and a rank-zero class has at most one. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TailRows
open TailScore
set_option maxHeartbeats 1800000

variable {X I : Type} [Fintype I] {hit : X → Finset I} {g : Finset X}
  {b c J Z : ℕ}

omit [Fintype I] in
theorem occupied (i : I) (h : 0 < load hit g i) : i ∈ touch hit g := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

theorem line (B : Finset I) (hb : g.card = b) (hz : B.card ≤ Z)
    (one : ∀ i ∉ B, load hit g i ≤ 1) :
    Nonempty (TailScore.Profile hit g 0 0 (b-1) Z) := by
  refine ⟨fun _ => 0,B,by simp,hz,?_⟩
  intro i
  by_cases hp : 0 < load hit g i
  · rw [ite_eq_left (occupied i hp),zero_mul,add_zero]
    by_cases hi : i ∈ B
    · rw [ite_eq_left hi]
      have hc : load hit g i ≤ b := (card_filter_le _ _).trans_eq hb
      omega
    · rw [ite_eq_right hi,add_zero]
      exact one i hi
  · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)

theorem plane (A B : Finset I) (hc : g.card = c) (hz : B.card ≤ Z)
    (hj : A.card + 2*B.card ≤ J)
    (small : ∀ i ∈ A, load hit g i < b)
    (one : ∀ i ∉ A, i ∉ B → load hit g i ≤ 1) :
    Nonempty (TailScore.Profile hit g (b-2) J (c-1-2*(b-2)) Z) := by
  let dim := fun i => (if i ∈ A then 1 else 0) + (if i ∈ B then 2 else 0)
  refine ⟨dim,B,?_,hz,?_⟩
  · unfold dim
    rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      Nat.cast_id,mul_comm B.card]
    exact hj
  intro i
  by_cases hp : 0 < load hit g i
  · rw [ite_eq_left (occupied i hp)]
    by_cases hi : i ∈ B
    · have hload : load hit g i ≤ c := (card_filter_le _ _).trans_eq hc
      have hdim : 2 ≤ dim i := by simp [dim,hi]
      have low := Nat.mul_le_mul_left (b-2) hdim
      rw [ite_eq_left hi]
      omega
    · rw [ite_eq_right hi,add_zero]
      by_cases ha : i ∈ A
      · have hl := small i ha
        rw [show dim i = 1 by simp [dim,ha,hi],mul_one]
        omega
      · exact (one i ha hi).trans (Nat.le_add_right _ _)
  · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)

end CST2.TailRows
#print axioms CST2.TailRows.occupied
#print axioms CST2.TailRows.line
#print axioms CST2.TailRows.plane
