import V16Lists
import V16Zero
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! A binomial envelope with an exact rational upper bound for e.
One label pair is chosen independently for each selected row. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Index
open V16Lists
set_option maxHeartbeats 2000000

theorem choose_bound {n h : ℕ} (hp : 0 < h) (hh : h ≤ n) :
    (n.choose h : ℚ) ≤ (68*n/(25*h:ℚ))^h := by
  have hn := hp.trans_le hh
  have he : (Real.exp 1) ≤ 68/25 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hpow : ((h:ℝ)/n+1)^n ≤ (68/25:ℝ)^h := by
    calc
      _ ≤ (Real.exp ((h:ℝ)/n))^n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = (Real.exp 1)^h := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
        congr 1
        field_simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _
  have hq : ((h:ℚ)/n+1)^n ≤ (68/25:ℚ)^h := by
    have hreal : (((h:ℚ)/n+1)^n : ℚ) ≤ (↑((68/25:ℚ)^h) : ℝ) := by
      push_cast
      exact hpow
    exact_mod_cast hreal
  apply (mul_le_mul_iff_left₀ (pow_pos (by positivity : (0:ℚ) < h/n) h)).mp
  refine le_trans ((V16Zero.coefficient (x:=(h:ℚ)/n) (by positivity) hh).trans hq) ?_
  rw [← mul_pow]
  apply le_of_eq
  congr 1
  field_simp

theorem pairs (l : ℕ) : ((l+1).choose 2 : ℚ) = ((l:ℚ)+1)*l/2 := by
  have h : (l+1).choose 2 * 2 = (l+1)*l := by
    exact (Nat.choose_succ_right_eq (l+1) 1).trans (by rw [Nat.choose_one_right, Nat.add_sub_cancel])
  apply (eq_div_iff (by decide : (2:ℚ) ≠ 0)).mpr
  exact_mod_cast h

theorem count {a : Sheet} (ha : Ready a) {l : ℕ} (hl : 0 < l) (hm : l+1 ≤ J a)
    (hh : a.z*l ≤ a.n) :
    (a.n.choose (a.z*l) : ℚ) * ((l+1).choose 2 : ℚ)^(a.z*l) ≤
      (68*a.n*J a/(25*2*a.z:ℚ))^(a.z*l) := by
  have hz := ha.truncation.1
  apply le_trans (mul_le_mul_of_nonneg_right (choose_bound (Nat.mul_pos hz hl) hh)
    (pow_nonneg (Nat.cast_nonneg ((l+1).choose 2)) (a.z*l)))
  rw [← mul_pow,pairs]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [Nat.cast_mul]
  calc
    _ = 68*a.n*((l:ℚ)+1)/(25*2*a.z:ℚ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hm) (by positivity)) (by positivity)

end CST2.V17Index
