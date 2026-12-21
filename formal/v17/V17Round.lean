import V16Lists
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Convert a natural-logarithm estimate to the rational 1/1024-bit
certificates. The three logarithms are rounded up separately. -/
open scoped Classical
noncomputable section
namespace CST2.V17Round
open V16Lists
set_option maxHeartbeats 2800000
set_option maxRecDepth 8500

theorem scale {q : ℕ} (hq : 2^309 < q^5) :
    309 * Real.log 2 ≤ 5 * Real.log q := by
  have h : (2:ℝ)^309 ≤ (q:ℝ)^5 := by exact_mod_cast hq.le
  have u := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at u
  push_cast at u
  exact u

theorem upper {q u : ℕ} {x : ℚ} (hq : 2^309 < q^5) (hx : 0 < x)
    (h : x^1024 ≤ (2:ℚ)^u) :
    Real.log x ≤ 5*u/(309*1024:ℝ) * Real.log q := by
  have h' : ((x:ℝ)^1024) ≤ (2:ℝ)^u := by exact_mod_cast h
  have h₀ := Real.log_le_log (by positivity) h'
  rw [Real.log_pow,Real.log_pow] at h₀
  push_cast at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_left (scale hq) (Nat.cast_nonneg (α:=ℝ) u)]

theorem extra {q u : ℕ} {e : Cost} {W : ℚ}
    (hn : 0 < e.n) (hs : 0 < e.s) (hw : 0 < W) (hq : 2^309 < q^5)
    (v : (ratio e W)^1024 ≤ (2:ℚ)^u) :
    1 + Real.log ((((e.s+1:ℕ):ℝ)*e.n)/(e.s*(W:ℝ))) ≤
    5*u/(309*1024:ℝ) * Real.log q := by
  let x := (((e.s+1:ℕ):ℝ)*e.n)/(e.s*(W:ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hi : (ratio e W : ℝ) = (68/25:ℝ)*x := by
    unfold ratio x
    push_cast
    field_simp
  have hb := upper hq (by unfold ratio; positivity) v
  rw [hi] at hb
  have he : Real.exp 1 ≤ (68/25:ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h := Real.log_le_log (mul_pos (Real.exp_pos 1) hx) (mul_le_mul_of_nonneg_right he hx.le)
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp] at h
  exact h.trans hb

theorem entropy (e : Cost) (W penalty : ℚ) (q : ℕ)
    (hn : 0 < e.n) (hm : 0 < e.m) (hs : 0 < e.s) (hc : 1 ≤ e.c)
    (hw : 0 ≤ W) (hp : 0 ≤ penalty) (hq : 2^309 < q^5)
    (bound : let r := ((e.s+1 : ℕ) : ℝ)
             (W:ℝ) * (e.s/r * Real.log q - Real.log ((e.c:ℝ)*e.m)/r -
               1 - Real.log (r*e.n/(e.s*(W:ℝ)))) ≤
             ((e.x:ℝ) + e.s*e.b*e.n/(r*e.m)+penalty)*Real.log q +
               Real.log ((e.n:ℝ)*2^160)/r) : V16Lists.entropy e W penalty := by
  intro u v w hu hv hw'
  rcases hw.eq_or_lt with he|hW
  · rw [← he,zero_mul]
    unfold right
    positivity
  have hq' : 0 < Real.log q := by
    linarith only [scale hq,Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hC := upper hq (by have : 0 < e.c := lt_of_lt_of_le zero_lt_one hc; positivity) hu
  have hV := extra hn hs hW hq hv
  have hN := upper hq (by positivity) hw'
  have hwr : 0 < (W:ℝ) := by positivity
  let r := ((e.s+1:ℕ):ℝ)
  have hr : 0 < r := by unfold r; positivity
  suffices h : ((W * left e u v : ℚ):ℝ) ≤ ((right e w + penalty : ℚ):ℝ) by exact_mod_cast h
  unfold left right
  dsimp only at bound
  push_cast at hC hN hV bound ⊢
  have hl := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC hr.le) hwr.le
  have hy := div_le_div_of_nonneg_right hN hr.le
  unfold r at hl hy
  push_cast at hl hy
  apply (mul_le_mul_iff_left₀ hq').mp
  have hv' := mul_le_mul_of_nonneg_left hV hwr.le
  simp only [div_eq_mul_inv,mul_inv_rev] at bound hl hy hv' ⊢
  linarith only [bound,hl,hy,hv']

end CST2.V17Round
