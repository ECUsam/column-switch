import Mathlib.Tactic.Ring

/-! A finite geometric envelope for the tensor support tests.
Doubling exponents avoids square roots. The upper multiplier stays
positive even when the lower geometric factor vanishes. -/
namespace CST2.GeoStep
set_option maxHeartbeats 1300000

theorem multiply {a b c d : ℕ} (ab : a < b) (cd : c ≤ d) (hd : 0 < d) :
    a*c < b*d :=
  lt_of_le_of_lt (Nat.mul_le_mul_left a cd) (Nat.mul_lt_mul_of_pos_right ab hd)

theorem progress {A B C D E H h e k M : ℕ} (hz : 0 < H) (he : 0 < E)
    (base : A^2 * B^(2*k) * C^(h*k+e) < D^2 * E^(2*k) * H^(h*k+e))
    (step : B^2 * C^h ≤ E^2 * H^h) (mk : k ≤ M) :
    A^2 * B^(2*M) * C^(h*M+e) < D^2 * E^(2*M) * H^(h*M+e) := by
  induction mk with
  | refl => exact base
  | @step m _ ih =>
    have add : h*(m+1)+e = h*m+e+h := by ring
    rw [Nat.mul_succ 2,add,pow_add,pow_add,pow_add,pow_add]
    calc
      _ = (A^2 * B^(2*m) * C^(h*m+e)) * (B^2 * C^h) := by ring
      _ < (D^2 * E^(2*m) * H^(h*m+e)) * (E^2 * H^h) :=
        multiply ih step (Nat.mul_pos (Nat.pow_pos he) (Nat.pow_pos hz))
      _ = _ := by ring

theorem propagate {A B C D E H h e k M u : ℕ} (hc : 0 < C) (ch : C ≤ H) (he : 0 < E)
    (base : A^2 * B^(2*k) * C^(h*k+e) < D^2 * E^(2*k) * H^(h*k+e))
    (step : B^2 * C^h ≤ E^2 * H^h) (mk : k ≤ M) (low : h*M+e ≤ 2*u) :
    A * B^M * C^u < D * E^M * H^u := by
  have hz := hc.trans_le ch
  let r := 2*u - (h*M+e)
  have eq : h*M+e+r = 2*u := Nat.add_sub_of_le low
  have hx := multiply (progress hz he base step mk) (Nat.pow_le_pow_left ch r) (Nat.pow_pos hz)
  rw [mul_assoc _ (C^(h*M+e)),mul_assoc _ (H^(h*M+e)),← pow_add,← pow_add,eq] at hx
  have hs : (A * B^M * C^u)^2 < (D * E^M * H^u)^2 := by
    rw [mul_pow,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      mul_comm M 2,mul_comm u 2]
    exact hx
  exact lt_of_not_ge fun hle => hs.not_ge (Nat.pow_le_pow_left hle 2)

end CST2.GeoStep
#print axioms CST2.GeoStep.multiply
#print axioms CST2.GeoStep.progress
#print axioms CST2.GeoStep.propagate
