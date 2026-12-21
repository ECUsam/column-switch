import TensorSetup

/-! Exact small-support exceptions to the geometric bound. Both
binomials are reduced using factorial quotients before kernel evaluation. -/
namespace CST2.GeoSmall
open TensorCover TensorSetup
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000

def checkedAt (p : Table) (M : ℕ) : Prop :=
  2^165 * p.N * numerator p M < denom p M

def ratio (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem ratio_eq (n k : ℕ) : ratio n k = n.choose k := by
  by_cases h : k ≤ n
  · rw [ratio,ite_eq_left h,Nat.choose_eq_factorial_div_factorial h]
  · rw [ratio,ite_eq_right h,Nat.choose_eq_zero_of_lt (not_le.mp h)]

theorem convert_bound (p : Table) (M : ℕ)
    (h : 2^165 * p.N * (p.ρ * p.ω M * ratio p.N M * p.a^M *
      ratio (p.m*M) (p.u M) * p.γ^(p.u M)) < denom p M) : checkedAt p M := by
  rw [ratio_eq,ratio_eq] at h
  exact h

theorem first {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    checkedAt (parameters q 16 16384 65536 1 18432) 1 := by
  rcases hq with rfl | rfl <;> apply convert_bound <;> decide +kernel

theorem second {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    checkedAt (parameters q 8 2048 32768 1 2432) 2 := by
  rcases hq with rfl | rfl <;> apply convert_bound <;> decide +kernel

theorem third {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    checkedAt (parameters q 8 256 8192 1 304) 2 := by
  rcases hq with rfl | rfl <;> apply convert_bound <;> decide +kernel

theorem last {q : ℕ} (hq : q = 2013265921^2 ∨ q = 2130706433^2) :
    checkedAt (parameters q 16 256 8192 2 640) 2 := by
  rcases hq with rfl | rfl <;> apply convert_bound <;> decide +kernel

end CST2.GeoSmall
#print axioms CST2.GeoSmall.ratio_eq
#print axioms CST2.GeoSmall.convert_bound
#print axioms CST2.GeoSmall.first
#print axioms CST2.GeoSmall.second
#print axioms CST2.GeoSmall.third
#print axioms CST2.GeoSmall.last
