import V17AbelLog

/-! The prefix estimates pay a single constant B. They can be
summed against any nonincreasing positive empirical frequency vector. -/
open Finset
noncomputable section
namespace CST2.V17Abel
set_option maxHeartbeats 3200000

theorem partial_sum {k : ℕ} {p f : ℕ → ℝ} {B : ℝ}
    (hd : ∀ i, i+1 < k+1 → p (i+1) ≤ p i)
    (h : ∀ v, 1 ≤ v → v ≤ k+1 → ∑ i ∈ range v, f i ≤ B) :
    ∑ i ∈ range (k+1), p i * f i ≤ p 0 * B - p k * (B - ∑ i ∈ range (k+1), f i) := by
  induction k with
  | zero =>
    rw [sum_range_one,sum_range_one]
    exact le_of_eq (by ring)
  | succ k ih =>
    have old := ih (fun i hi => hd i (by omega)) (fun v h₁ h₂ => h v h₁ (by omega))
    have safety := mul_nonneg (sub_nonneg.mpr (hd k (by omega)))
      (sub_nonneg.mpr (h (k+1) (by omega) (by omega)))
    rw [sum_range_succ,sum_range_succ (n:=k+1) (f:=f)]
    linarith only [old,safety]

theorem abel {L : ℕ} {p f : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hp : ∀ i, i < L → 0 < p i ∧ p i ≤ 1)
    (hd : ∀ i, i+1 < L → p (i+1) ≤ p i)
    (h : ∀ v, 1 ≤ v → v ≤ L → ∑ i ∈ range v, f i ≤ B) :
    ∑ i ∈ range L, p i * f i ≤ B := by
  cases L with
  | zero => simpa
  | succ k =>
    have f₀ := mul_le_of_le_one_left hB (hp 0 (by omega)).2
    have fk := mul_nonneg (hp k (by omega)).1.le (sub_nonneg.mpr (h (k+1) (by omega) le_rfl))
    exact (partial_sum hd h).trans ((sub_le_self _ fk).trans f₀)

theorem weighted {n s L : ℕ} {p e : ℕ → ℝ} {C B : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hL : L ≤ n) (hB : 0 ≤ B)
    (hp : ∀ i, i < L → 0 < p i ∧ p i ≤ 1)
    (hd : ∀ i, i+1 < L → p (i+1) ≤ p i)
    (hw : 0 < ∑ i ∈ range L, p i)
    (he : ∀ v, 1 ≤ v → v ≤ L →
      ∑ i ∈ range v, e i ≤ (v:ℝ)*C + Real.log (n.choose v : ℝ) + B) :
    ∑ i ∈ range L, p i * (e i - ((s:ℝ)+1) * Real.log (p i)) ≤
      (∑ i ∈ range L, p i)*C + B + ((s:ℝ)+1)*(∑ i ∈ range L, p i)*
        Real.log (((s:ℝ)+1)*n/((s:ℝ)*(∑ i ∈ range L, p i))) := by
  let f := fun i => e i - C - ((s:ℝ)+1)*Real.log (weight n s i)
  have hf : ∀ v, 1 ≤ v → v ≤ L → ∑ i ∈ range v, f i ≤ B := by
    intro v hv hx
    unfold f
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [he v hv hx,choose (hx.trans hL) s]
  have hsum :
      ∑ i ∈ range L, p i * (e i - ((s:ℝ)+1) * Real.log (p i)) =
        (∑ i ∈ range L, p i) * C + (∑ i ∈ range L, p i * f i) +
          ((s:ℝ)+1) * (∑ i ∈ range L, p i * (Real.log (weight n s i) - Real.log (p i))) := by
    rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f
    ring
  rw [hsum, mul_assoc ((s:ℝ)+1) (∑ i ∈ range L, p i)]
  exact add_le_add (add_le_add_right (abel hB hp hd hf) _)
    (mul_le_mul_of_nonneg_left (logarithm hn hs hL hp hw) (by positivity))

end CST2.V17Abel
