import ExposurePairs

/-! Relate the support counters to the seed image dimensions. Two
independent differences cannot be supported in one rank-one block. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureSizes
open ExposureLabels ExposureRank ExposureSeed
set_option maxHeartbeats 2800000

variable {R F : Type} [Field F] {b : ℕ}

theorem scalar_rank (v : Fin b → F) :
    finrank F (LinearMap.range (dot (F:=F) v)) = if v ≠ 0 then 1 else 0 := by
  by_cases hv : v ≠ 0
  · rw [ite_eq_left hv]
    refine le_antisymm ((Submodule.finrank_le _).trans_eq (finrank_self F)) ?_
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    apply hv
    funext j
    have hj : v j ∈ LinearMap.range (dot (F:=F) v) :=
      LinearMap.mem_range.mpr ⟨_,atBasis (F:=F) v j⟩
    rw [he,Submodule.mem_bot] at hj
    exact hj
  · rw [ite_eq_right hv,not_not.mp hv,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro v
    simp [dot]

variable [Fintype R]

theorem scalar_dim (x : R → Fin b → F) :
    (∑ i, finrank F (LinearMap.range (dot (F:=F) (x i)))) = (support x).card := by
  rw [support,card_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [scalar_rank]
  by_cases h : x i = 0 <;> simp [h]

theorem scalar_pos (x : R → Fin b → F) : 1 ≤ (support x).card ↔ x ≠ 0 := by
  change 0 < (support x).card ↔ _
  rw [card_pos,Function.ne_iff]
  simp only [support,Finset.Nonempty,mem_filter,mem_univ,true_and,Pi.zero_apply]

theorem scalar_upper (x : R → Fin b → F) : (support x).card ≤ Fintype.card R :=
  card_le_univ _

theorem pair_upper (x : R → Fin b → F × F) :
    (∑ i, ExposureRank.rank (x i)) ≤ 2 * Fintype.card R := by
  calc
    _ ≤ ∑ _i : R, 2 := sum_le_sum fun i _ => rank_le (x i)
    _ = _ := by simp [mul_comm]

theorem pair_lower (x : R → Fin b → F × F) (hu : (fun i j => (x i j).1) ≠ 0)
    (hv : ∀ a : F, (fun i j => (x i j).2) ≠ a • (fun i j => (x i j).1)) :
    2 ≤ ∑ i, ExposureRank.rank (x i) := by
  by_contra! h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  change (x i j).1 ≠ 0 at hj
  have nz : ExposureRank.rank (x i) ≠ 0 := by
    intro hz
    apply hj
    rw [rank_zero _ hz]
    rfl
  have sum := sum_erase_add univ (fun l => ExposureRank.rank (x l)) (mem_univ i)
  have one : ExposureRank.rank (x i) = 1 := by omega
  have rest : ∀ l, l ≠ i → x l = 0 := by
    intro l hl
    have le := single_le_sum (f := fun r => ExposureRank.rank (x r))
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hl,mem_univ l⟩)
    apply rank_zero
    omega
  obtain ⟨v,_,line⟩ := on_line _ one
  have nzv : v.1 ≠ 0 := by
    obtain ⟨a,ha⟩ := line j
    intro he
    exact hj (by rw [← ha,Prod.smul_fst,he,smul_zero])
  apply hv (v.2/v.1)
  funext l k
  change (x l k).2 = v.2/v.1 * (x l k).1
  by_cases hl : l = i
  · subst l
    obtain ⟨a,ha⟩ := line k
    rw [← ha,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,
        mul_left_comm (v.2/v.1),div_mul_cancel₀ _ nzv]
  · rw [rest l hl]
    simp

end CST2.ExposureSizes
#print axioms CST2.ExposureSizes.scalar_rank
#print axioms CST2.ExposureSizes.scalar_dim
#print axioms CST2.ExposureSizes.scalar_pos
#print axioms CST2.ExposureSizes.scalar_upper
#print axioms CST2.ExposureSizes.pair_upper
#print axioms CST2.ExposureSizes.pair_lower
