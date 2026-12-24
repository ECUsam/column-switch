import LocalRates
import Mathlib.Data.Nat.Choose.Basic

namespace RationalSwitch.Numeric

def multFee (p : ℚ) (n l : ℕ) : ℚ :=
  let b := 1024 + l
  let r := l + 1
  let A := 1024 + 3*l
  (Nat.choose n (b+r) : ℚ) / Nat.choose (A-r) b * (96 / p)^r

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- Exact binomial quotient. The conversion to descending products avoids
expanding the binomial recursion. Evaluation uses only kernel reduction. -/
theorem multRates (koala compact : Bool) :
    multFee (prime koala) (points compact) (degree compact) < 1 / 2^200 := by
  unfold multFee
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  cases koala <;> cases compact <;> decide +kernel

end RationalSwitch.Numeric
