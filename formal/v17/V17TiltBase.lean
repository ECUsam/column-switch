import V17Core

/-! A finite change of measure on the support. Neither a positive
lower bound on the posterior nor positive weights away from it are needed. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Tilt
open V17Core
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem gibbs (u v W : X → ℝ) (hu : ∀ x, 0 ≤ u x) (hs : ∑ x, u x = 1)
    (hv : ∀ x, 0 < v x) (hn : ∀ x, 0 ≤ W x) (hp : ∀ x, 0 < u x → 0 < W x) :
    0 < (∑ x, v x * W x) ∧
    (∑ x, u x * Real.log (W x)) ≤ divg u v + Real.log (∑ x, v x * W x) := by
  let Z := ∑ x, v x * W x
  have hz : 0 < Z := by
    apply sum_pos' (fun x _ => mul_nonneg (hv x).le (hn x))
    by_contra! h
    have he : ∑ x, u x = 0 := sum_eq_zero fun x hx =>
      le_antisymm (le_of_not_gt fun g => (h x hx).not_gt (mul_pos (hv x) (hp x g))) (hu x)
    exact zero_ne_one (he.symm.trans hs)
  refine ⟨hz,?_⟩
  have point (x : X) : u x * Real.log (W x) ≤
      u x * Real.log (u x / v x) + u x * Real.log Z + v x * W x / Z - u x := by
    rcases (hu x).eq_or_lt with hx|hx
    · rw [← hx,zero_mul,zero_mul,zero_mul,zero_add,zero_add,sub_zero]
      exact div_nonneg (mul_nonneg (hv x).le (hn x)) hz.le
    have h := hp x hx
    have g := hv x
    have aux := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos (div_pos (mul_pos g h) hz) hx)) hx.le
    rw [Real.log_div (by positivity) hx.ne', Real.log_div (by positivity) hz.ne',
      Real.log_mul g.ne' h.ne', mul_sub _ _ 1, mul_div_cancel₀ _ hx.ne'] at aux
    rw [Real.log_div hx.ne' g.ne']
    linarith
  have a := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, hs, one_mul, ← sum_div] at a
  change _ ≤ divg u v + _ + Z / Z - 1 at a
  rw [div_self hz.ne',add_sub_cancel_right] at a
  exact a

def pair (u : X → ℝ) (w : Y → ℝ) (t : X × Y) := u t.1 * w t.2

theorem unfold_pair (u : X → ℝ) (w : Y → ℝ) (f : X × Y → ℝ) :
    ∑ t, pair u w t * f t = ∑ x, u x * ∑ y, w y * f (x,y) := by
  rw [Fintype.sum_prod_type]
  simp only [pair,mul_sum,mul_assoc]

theorem total {u : X → ℝ} {w : Y → ℝ} (hu : ∑ x, u x = 1) (hw : ∑ y, w y = 1) :
    ∑ t, pair u w t = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pair,← mul_sum,hw,mul_one,hu]

theorem tensor {u v : X → ℝ} {a b : Y → ℝ} (hu : ∑ x, u x = 1) (ha : ∑ y, a y = 1)
    (hv : ∀ x, 0 < v x) (hb : ∀ y, 0 < b y) :
    divg (pair u a) (pair v b) = divg u v + divg a b := by
  have point (x : X) (y : Y) : u x * a y * Real.log (u x * a y / (v x * b y)) =
      u x * Real.log (u x / v x) * a y + u x * (a y * Real.log (a y / b y)) := by
    by_cases hx : u x = 0
    · simp [hx]
    by_cases hy : a y = 0
    · simp [hy]
    rw [← div_mul_div_comm, Real.log_mul (div_ne_zero hx (hv x).ne') (div_ne_zero hy (hb y).ne')]
    ring
  unfold divg
  rw [Fintype.sum_prod_type]
  simp only [pair,point,sum_add_distrib,← mul_sum,ha,mul_one,← sum_mul,hu,one_mul]

end CST2.V17Tilt
