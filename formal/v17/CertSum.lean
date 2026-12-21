import SharpEntry

/-! Kernel arithmetic bridge for each weighted witness sum. Each intermediate
rank contributes at most 1/8192, and the endpoint has a single direct term.
The small-cardinality bounds are uniform over all three schedules. -/
open Finset
namespace CST2.CertSum
set_option maxHeartbeats 1500000

theorem small_sum (s : Finset ℕ) (f : ℕ → ℚ) (b : ℚ)
    (hs : s ⊆ Icc 2 38) (hb : 0 ≤ b) (h : ∀ j ∈ s, f j ≤ b) :
    (∑ j ∈ s, f j) ≤ 38 * b := by
  have hc : s.card ≤ 38 := (card_le_card hs).trans (by decide +kernel)
  calc
    _ ≤ ∑ _j ∈ s, b := sum_le_sum h
    _ = (s.card : ℚ) * b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 38 * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb

/-- The endpoint is not counted in the rank sieve. The intermediate
part costs at most 38²/8192 ≤ 1/4 even without rank pruning. -/
theorem fold_bound (strong packed : Bool) (Q n Z T L m R k i : ℕ)
    (hi : i ∈ ({1,2,3} : Finset ℕ)) (hR : R = 27 ∨ R = 34)
    (hterm :
      let a := SingleReply.free (decide (i=1))
      let S := Witness.threshold packed k i R
      let J := R+a
      ∀ j ∈ Icc 2 J, j < J → ∀ d ∈ Witness.ranks strong n (Retain.rate n Z T) S j,
        (((j.choose d:ℚ) * ((Q:ℚ)*L)^d *
          ((L:ℚ)*n*Retain.rate n Z T^(d-2))^(j-d)) *
          SharpFit.cost Q m (j-a) / WitnessMass.denom S j) *
          ((2:ℚ)^(129*(i+1))) ≤ 1/8192)
    (hend :
      let a := SingleReply.free (decide (i=1))
      let S := Witness.threshold packed k i R
      let J := R+a
      (((Q:ℚ)*L)^J * SharpFit.cost Q m (J-a) / WitnessMass.denom S J) *
        ((2:ℚ)^(129*(i+1))) ≤ 13/8) :
    SharpEntry.budget strong packed Q n Z T L m R k i *
      ((2:ℚ)^(129*(i+1))) ≤ 15/8 := by
  let a := SingleReply.free (decide (i=1))
  let S := Witness.threshold packed k i R
  let J := R+a
  have hJ : 2 ≤ J := (SingleReply.scheduled packed k i R hi hR).large
  have hu : J ≤ 38 := by
    unfold J a SingleReply.free
    split <;> omega
  let f := fun j =>
    Witness.count strong Q n L (Retain.rate n Z T) S J j *
      SharpFit.cost Q m (j-a) / WitnessMass.denom S j * ((2:ℚ)^(129*(i+1)))
  unfold SharpEntry.budget SharpFit.p
  dsimp only
  rw [sum_mul]
  change (∑ j ∈ Icc 2 J, f j) ≤ 15/8
  have hmem : J ∈ Icc 2 J := mem_Icc.mpr ⟨hJ, le_rfl⟩
  rw [← add_sum_erase _ _ hmem]
  refine le_trans (b := (13:ℚ)/8 + 38 * (38 * (1/8192))) ?_ (by decide +kernel)
  apply add_le_add
  · unfold f
    rw [Witness.count, ite_eq_right (lt_irrefl J)]
    exact hend
  · refine small_sum _ _ _ ?_ (by decide +kernel) ?_
    · intro j hj
      obtain ⟨h₂,hjJ⟩ := mem_Icc.mp (mem_erase.mp hj).2
      exact mem_Icc.mpr ⟨h₂,hjJ.trans hu⟩
    · intro j hj
      obtain ⟨hne,hm⟩ := mem_erase.mp hj
      have hjJ : j < J := lt_of_le_of_ne (mem_Icc.mp hm).2 hne
      unfold f
      rw [Witness.count, ite_eq_left hjJ, sum_mul, sum_div, sum_mul]
      refine small_sum _ _ _ ?_ (by decide +kernel) (hterm j hm hjJ)
      intro d hd
      obtain ⟨h₂,hdj⟩ := mem_Icc.mp (mem_filter.mp hd).1
      exact mem_Icc.mpr ⟨h₂,hdj.trans (hjJ.le.trans hu)⟩

end CST2.CertSum
#print axioms CST2.CertSum.small_sum
#print axioms CST2.CertSum.fold_bound
