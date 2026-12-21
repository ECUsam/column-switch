import TensorCover
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Exact comparison for the large supports of E.3. Retain just the
u-th nonnegative summand of the binomial expansion at x and y.
All powers are natural powers and the common factor is positive. -/
open Finset
namespace CST2.GeoChoose
open TensorCover
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600

theorem summand (x y m u : ℕ) (hi : u ≤ m) :
    m.choose u * x^u * y^(m-u) ≤ (x+y)^m := by
  rw [add_pow,show m.choose u * x^u * y^(m-u) = x^u * y^(m-u) * m.choose u by ac_rfl]
  simp only [Nat.cast_id]
  exact single_le_sum (f:=fun j => x^j * y^(m-j) * m.choose j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem price (p : TensorCover.Table) (x y r M : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hq : 1 < p.q) (hw : p.ω M ≤ r)
    (lo : p.b*M ≤ p.u M) (hi : p.u M ≤ p.m*M)
    (bound : (2^165*p.N*p.ρ*r) * (p.N*p.a*(x+y)^p.m*p.q^p.b)^M * (y*p.γ)^(p.u M) <
      (p.q-1)*(y^p.m)^M*(x*p.q)^(p.u M)) :
    2^165 * p.N * TensorCover.numerator p M < TensorCover.denom p M := by
  let c := x^(p.u M) * y^(p.m*M) * p.q^(p.b*M)
  have hpos : 0 < c := Nat.mul_pos (Nat.mul_pos (pow_pos hx _) (pow_pos hy _))
    (pow_pos (Nat.zero_lt_of_lt hq) _)
  have hy' : y^(p.m*M) = y^(p.m*M-p.u M)*y^(p.u M) := by
    rw [← pow_add,Nat.sub_add_cancel hi]
  have hq' : p.q^(p.u M) = p.q^(p.u M-p.b*M)*p.q^(p.b*M) := by
    rw [← pow_add,Nat.sub_add_cancel lo]
  let k := 2^165*p.N*p.ρ*p.a^M*p.q^(p.b*M)*y^(p.u M)*p.γ^(p.u M)
  apply (mul_lt_mul_iff_left₀ hpos).mp
  calc
    _ = k * (p.ω M * p.N.choose M *
        ((p.m*M).choose (p.u M) * x^(p.u M) * y^(p.m*M-p.u M))) := by
      unfold c k numerator
      rw [hy']
      ac_rfl
    _ ≤ k * (r * p.N^M * (x+y)^(p.m*M)) :=
      Nat.mul_le_mul_left k (Nat.mul_le_mul (Nat.mul_le_mul hw (Nat.choose_le_pow _ _))
        (summand _ _ _ _ hi))
    _ = (2^165*p.N*p.ρ*r) * (p.N*p.a*(x+y)^p.m*p.q^p.b)^M * (y*p.γ)^(p.u M) := by
      unfold k
      simp only [mul_pow,← pow_mul]
      ring
    _ < (p.q-1)*(y^p.m)^M*(x*p.q)^(p.u M) := bound
    _ = denom p M * c := by
      unfold c denom
      rw [← pow_mul,mul_pow,hq']
      ring

end CST2.GeoChoose
#print axioms CST2.GeoChoose.summand
#print axioms CST2.GeoChoose.price
