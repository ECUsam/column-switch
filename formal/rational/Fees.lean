import Numeric

namespace RationalSwitch.Numeric

def prime (koala : Bool) : ℚ := if koala then 2130706433 else 2013265921

def eta (koala lite compact gate : Bool) : ℚ :=
  if gate then
    if compact then (2100 / 32768 : ℚ)^30 else (1836 / 16384 : ℚ)^37
  else
    (if lite then (37099 / 98304 : ℚ)^84 else (42199 / 131072 : ℚ)^72)
      + 1 / (prime koala)^6

def betaBound : ℚ := 1 / 10000 / 2^128

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
/-- The same two gate normalizations cover all eight field/profile pairs. -/
theorem fees (koala lite compact : Bool) :
    let e := eta koala lite compact
    (∀ i, 0 ≤ e i) ∧ 0 ≤ betaBound ∧ 2^128 * betaBound ≤ 1/10000 ∧
    max (e false) (e true) ≤ 1/2^115 ∧
    2^128 * max (8083118338527113 * e false / 2^64)
      (4047105660233115 * e true / 2^64) ≤ 54268/100000 := by
  cases koala <;> cases lite <;> cases compact <;>
    simp only [Bool.forall_bool] <;> decide +kernel

end RationalSwitch.Numeric
