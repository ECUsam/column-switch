import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Goldilocks C.3. Exact rational certificates for the gate
polynomial and the strict margin. No analytic root finder is used. -/
open Finset
noncomputable section
namespace CST2.GoldGap
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200

def D : ℚ := 4*(574716/10000)/56
def B := 6-D
def H : ℚ := 29/2
def a : ℚ := 379656/1000000
def U : ℚ := 591233/1000000
def r : ℚ := 284/1000
def f (t : ℚ) := 3*t^2 - 2*t^3
def g (e : ℚ) := 2*a*B*H-6*H*a^2-(H*B+B^2+6*H*a)*e+(8*H+12*B)*e^2-57*e^3

def A₀ := 8*H+12*B-57*(1/2+2*r)
def A₁ := -(H*B+B^2+6*H*a)+57*(r+r^2)
def A₂ := 2*a*B*H-6*H*a^2-57*r^2/2

theorem quadratic (A b c x : ℚ) (ha : 0 < A) (hd : b^2-4*A*c ≤ 0) :
    0 ≤ A*x^2+b*x+c := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*A by linarith)
  nlinarith only [hd,sq_nonneg (2*A*x+b)]

theorem minor (e : ℚ) (he : e ≤ 1/2) : 0 ≤ g e := by
  have hi : g e = (A₀*e^2+A₁*e+A₂) + 57*(1/2-e)*(e-r)^2 := by
    unfold g A₀ A₁ A₂
    ring
  rw [hi]
  exact add_nonneg (quadratic _ _ _ _ (by decide +kernel) (by decide +kernel))
    (mul_nonneg (mul_nonneg (by decide) (sub_nonneg.mpr he)) (sq_nonneg _))

theorem polynomial (m e : ℚ) (h₀ : 0 ≤ e) (h₁ : e ≤ 1/2) :
    0 ≤ H*(m-a)^2 + e*(2*B*m-6*m^2-e*(B+6*m)+8*e^2) := by
  let u := H-6*e
  let v := -2*H*a+e*(2*B-6*e)
  let w := H*a^2+e^2*(8*e-B)
  have hp : 0 < u := by unfold u H; linarith
  have hd : v^2-4*u*w = -4*e*g e := by unfold u v w g H; ring
  have h := quadratic u v w m hp (by
    rw [hd]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by decide) h₀)
      (minor e h₁))
  convert h using 1
  unfold u v w
  ring

def localScore (x y v : ℚ) :=
  f x + f y - f v - 6*v*(x-v)*(y-v) -
    (v^3+3*v^2*(1-x-y+v)) + D*v^2

def tangent (m : ℚ) := (D-H)*m^2 + H*(2*a*m-a^2)

theorem gate (x y v : ℚ) (hv : v ≤ (x+y)/2) (he : 0 ≤ 1-x-y+v) (hv₀ : 0 ≤ v) :
    tangent ((x+y)/2) ≤ localScore x y v := by
  let m := (x+y)/2
  let e := m-v
  have hp := polynomial m e (sub_nonneg.mpr hv) (by unfold e m; linarith)
  have hq : 0 ≤ 6*(1-x-y+v)*((x-y)/2)^2 :=
    mul_nonneg (mul_nonneg (by decide) he) (sq_nonneg _)
  rw [← sub_nonneg]
  convert add_nonneg hp hq using 1
  unfold tangent localScore e m f B
  ring

def M : ℚ := 220000
def n : ℚ := 262144
def T : ℚ := 99514
def Z : ℚ := 37785
def τ := T/n
def ρ := Z/n
def V := ρ + (τ-ρ)/M
def rep := D/3+(2*D/3+2)*ρ
def low (v : ℚ) := (D-H)*v+H*(2*a*τ-a^2)
def high := ((M-1)*(M-2)*U+3*(M-1)*rep+D)/M^2

theorem numerical : D/3 > 1 ∧ D < H ∧
    T^2-n*Z = -2074844 ∧ high+248/100000000 < low V := by decide +kernel

theorem reject {v score : ℚ} (hv : v ≤ V) (hl : low v ≤ score) (hu : score ≤ high) : False := by
  have he : low V ≤ low v := add_le_add
    (mul_le_mul_of_nonpos_left hv (sub_nonpos.mpr numerical.2.1.le)) (le_refl _)
  linarith only [he,hl,hu,numerical.2.2.2]

end CST2.GoldGap
#print axioms CST2.GoldGap.quadratic
#print axioms CST2.GoldGap.minor
#print axioms CST2.GoldGap.polynomial
#print axioms CST2.GoldGap.gate
#print axioms CST2.GoldGap.numerical
#print axioms CST2.GoldGap.reject
