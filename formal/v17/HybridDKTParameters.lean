import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-! Exact constants for the scalar input to the Hybrid proof.

DKT (2026/2056, 2 November 2026), equations (24)--(28) and (40).
We specialize to n = 4k and a = T/n ≤ 1/2, so the rate lies on the
upper branch and no clipping of a is needed. B_Z is not an argument
of the scalar list inequality. No MCA or line-exception bound is used.
All source parameters use exact rational or integer comparisons. -/
namespace CST2.HybridDKT
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def slope (n k T : ℕ) : ℚ :=
  3 * (1 - (T : ℚ) / n) / (2 * (2 - (k : ℚ) / n))

def margin (n k T : ℕ) : ℚ :=
  let d := ((k - 1 : ℕ) : ℚ) / n
  let a := (T : ℚ) / n
  let u := slope n k T
  (u * a^2 / (2*d) - a * u^2 / 2 + d * u^3 / 6) -
    (u / 2 - u^2 / 2 + u^3 / 3)

/-- Integer form of the upper-branch test at rate 1/4. -/
def curve (n T : ℕ) : Prop := 6*T*n + 4*n^2 < 31*T^2

/-- At rate 1/4, DKT (28) with ceiling m, floor b = B_partial,
and ceiling j = B_jet. The B_Z choice does not affect (40). -/
def inputs (n k T m b j : ℕ) : Prop :=
  let u := slope n k T
  let v := margin n k T
  let C := 4 * (2*u + 3)
  2 ≤ k ∧ n = 4*k ∧ k < T ∧ 2*T ≤ n ∧ curve n T ∧
  0 < u ∧ u ≤ 1/2 ∧ 0 < v ∧ 0 < m ∧
  ((m-1 : ℕ) : ℚ) * v < C ∧ C ≤ (m : ℚ) * v ∧
  (b : ℚ) ≤ u*m ∧ u*m < (b : ℚ)+1 ∧
  0 < j ∧ (j-1)*(k-1) < m*T ∧ m*T ≤ j*(k-1)

theorem upper_branch :
    (11 - 1/4 : ℚ)^2 < 9*13 ∧
    slope 65536 16384 30920 = 12981/28672 ∧
    inputs 65536 16384 30920 6895 3121 13014 := by
  unfold inputs curve
  decide +kernel

def numerator (n k T b j : ℕ) : ℕ :=
  4 * (k-1) * (n-(k-1)) * j * b + (2*j*b+j) * (T-(k-1))

theorem exact_cap :
    numerator 65536 16384 30920 3121 13014 = 130831386506392698 ∧
    30920 - (16384-1) = (14537 : ℕ) ∧
    8999889007800 * 14537 < 130831386506392698 ∧
    130831386506392698 < 8999889007801 * 14537 := by
  decide +kernel

end CST2.HybridDKT
#print axioms CST2.HybridDKT.upper_branch
#print axioms CST2.HybridDKT.exact_cap
