import Fees

namespace RationalSwitch.Numeric

def anc (p n T L : ℚ) : ℚ :=
  let q := p^2
  let Q := p^6
  let τ := (2:ℚ)^40
  let A := q * L / (1 - (n - T) / q)
  361 * L * (L - 1) / (2 * Q^2) + 196 * A^3 / (Q^2 * τ * (τ - 1) * (τ - n))

def proj (p n T L : ℚ) : ℚ :=
  let q := p^2
  let Q := p^6
  let σ := 1 - (n - T) / q
  (2 * L + 2^40) / Q + L / (σ * q^4) + 2 * (q * L / σ) / Q^2

def len (lite : Bool) : ℚ := if lite then 98304 else 131072
def threshold (lite : Bool) : ℚ := if lite then 37100 else 42200
def listCap (lite : Bool) : ℚ := if lite then 6802001278786 else 8248225287196
def degree (compact : Bool) : ℕ := if compact then 359 else 271
def points (compact : Bool) : ℕ := if compact then 32768 else 16384

def link (p : ℚ) (l : ℕ) : ℚ := (31 + l) / (p^6 - p^3 - p^2 + p)

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

/-- Numerical instantiation, using the external scalar list caps as inputs.
The middle inequality justifies J=L after taking the floor. -/
theorem headRates (koala lite : Bool) :
    let p := prime koala
    let n := len lite
    let T := threshold lite
    let L := listCap lite
    let σ := 1 - (n - T) / p^2
    0 < σ ∧ L ≤ L / σ ∧ L / σ < L + 1 ∧
    0 ≤ anc p n T L ∧ 0 ≤ proj p n T L ∧
    anc p n T L + proj p n T L < betaBound := by
  cases koala <;> cases lite <;> decide +kernel

theorem tailRates (koala compact : Bool) :
    let p := prime koala
    let l := degree compact
    0 < p^6 - p^3 - p^2 + p ∧ 0 ≤ link p l ∧
    link p l < betaBound ∧ 2 / p^6 < betaBound ∧
    1024 + l + (l + 1) ≤ 1024 + 3*l ∧
    1024 + 5*32 + l - 1 < 1024 + 3*l ∧
    1 + (2*131072 - 1) + (2*points compact - 1) ≤ 327679 := by
  cases koala <;> cases compact <;> decide +kernel

end RationalSwitch.Numeric
