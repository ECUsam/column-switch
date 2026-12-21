import V16TailRate
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integer-power certificates for the two scalar distance failures.
The coefficient of degree z in (1+x)^n is paid by the entire expansion
at x = 1/16 or 1/32. Grouping the powers into blocks keeps every
closed numerical comparison small enough to verify in the kernel. -/
open Finset
namespace CST2.V16Zero
open V16Tail
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500

theorem coefficient {n z : ℕ} {x : ℚ} (hx : 0 ≤ x) (hz : z ≤ n) :
    (n.choose z : ℚ) * x^z ≤ (x+1)^n := by
  rw [add_pow,mul_comm]
  simp only [one_pow,mul_one]
  exact single_le_sum (f:= fun i => x^i * (n.choose i : ℚ))
    (fun i _ => mul_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))
    (mem_range.mpr (Nat.lt_succ_of_le hz))

theorem count {k n z a w : ℕ} (hz : z ≤ n) (hn : n = a*k)
    (h : ((1/2^w:ℚ)+1)^a ≤ 2^2) :
    (n.choose z : ℚ) ≤ 2^(2*k+w*z) := by
  have hc := coefficient (x:=(1:ℚ)/2^w) (by positivity) hz
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at hc
  have hh : ((1/2^w:ℚ)+1)^n ≤ (2^2:ℚ)^k := by
    rw [hn,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h k
  have hq := (div_le_iff₀ (by positivity : 0 < ((2:ℚ)^w)^z)).mp (hc.trans hh)
  rw [← pow_mul,← pow_mul,← pow_add] at hq
  exact hq

theorem inflate {r : ℚ} {z l : ℕ} (hr : 0 ≤ r) (h : r ≤ 9/8) (hz : z ≤ 4*l) :
    r^z ≤ 2^l := by
  calc
    _ ≤ (9/8:ℚ)^z := pow_le_pow_left₀ hr h _
    _ ≤ (9/8:ℚ)^(4*l) := pow_le_pow_right₀ (by decide +kernel) hz
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by decide +kernel) (by decide +kernel) _

theorem budget {q c r : ℚ} {k z l u b : ℕ}
    (hq : (2:ℚ)^61 ≤ q) (hc' : c ≤ 2^u)
    (hr : 0 ≤ r) (hr' : r*q ≤ 9/8)
    (hz : z ≤ 4*l) (hk : k ≤ z) (h : u+l+b ≤ 61*(z-k)) :
    q^k * c * r^z ≤ 1/2^b := by
  have hq₀ : 0 < q := lt_of_lt_of_le (by decide +kernel) hq
  apply (le_div_iff₀ (by positivity : 0 < (2:ℚ)^b)).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hq₀ z)).mp
  have hi := inflate (mul_nonneg hr hq₀.le) hr' hz
  have hh : c * (r*q)^z * 2^b ≤ q^(z-k) := by
    calc
      _ ≤ 2^u * 2^l * 2^b :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hc' hi (pow_nonneg (mul_nonneg hr hq₀.le) _) (by positivity))
          (by positivity)
      _ = (2:ℚ)^(u+l+b) := by rw [pow_add,pow_add]
      _ ≤ (2:ℚ)^(61*(z-k)) := pow_le_pow_right₀ (by decide +kernel) h
      _ ≤ q^(z-k) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by decide +kernel) hq _
  calc
    _ = q^k * (c * (r*q)^z * 2^b) := by rw [mul_pow]; ring
    _ ≤ q^k * q^(z-k) := mul_le_mul_of_nonneg_left hh (pow_nonneg hq₀.le _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hk]; simp

theorem check {q k n d Z a w l b : ℕ}
    (hq : (2:ℚ)^61 ≤ q)
    (hr : (1/(q:ℚ) + (((k-1:ℕ):ℚ)/n)^d)*q ≤ 9/8)
    (hn : n = a*k) (h : ((1/2^w:ℚ)+1)^a ≤ 2^2)
    (hZ : Z+1 ≤ n) (hz : Z+1 ≤ 4*l) (hk : k ≤ Z+1)
    (hu : 2*k+w*(Z+1)+l+b ≤ 61*((Z+1)-k)) :
    rate q k n d Z ≤ 1/2^b := by
  have hq₀ : (0:ℚ) < q := lt_of_lt_of_le (by decide +kernel) hq
  have hn₀ : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hZ
  exact budget hq (count hZ hn h) (by positivity) hr hz hk hu

theorem sharp {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    rate (p^2) 2048 32768 19 2283 ≤ 1/2^256 ∧
    rate (p^2) 256 8192 15 293 ≤ 1/2^256 := by
  constructor
  · apply check (a:=16) (w:=4) (l:=571)
    all_goals rcases hp with rfl|rfl <;> decide +kernel
  · apply check (a:=32) (w:=5) (l:=74)
    all_goals rcases hp with rfl|rfl <;> decide +kernel

theorem both {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    rate (p^2) 2048 32768 19 2283 ≤ 7/2^160 ∧
    rate (p^2) 256 8192 15 293 ≤ 7/2^160 := by
  have h : (1:ℚ)/2^256 ≤ 7/2^160 := by decide +kernel
  exact ⟨(sharp hp).1.trans h,(sharp hp).2.trans h⟩

end CST2.V16Zero
