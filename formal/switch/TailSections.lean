import RationalLink
import Mathlib.Algebra.Polynomial.Expand

/-!
# Exponent classes and direct long division

A block keeps coefficients u + μv. It is linear over polynomials in X^μ.
The monic denominator D is normalized over the challenge field. A monic Δ
and a polynomial K witnessing K D = Δ(X^μ) are supplied by the construction.
-/

noncomputable section
open Polynomial
namespace ColumnSwitch.Tail
variable {F : Type} [Field F] {μ : ℕ}

/-- The u-th polynomial in the decomposition by exponent classes. -/
def block (u : Fin μ) (p : F[X]) : F[X] :=
  ∑ v ∈ Finset.range (p.natDegree + 1), monomial v (p.coeff (v * μ + u.val))

theorem block_coeff (u : Fin μ) (p : F[X]) (v : ℕ) :
    (block u p).coeff v = p.coeff (v * μ + u.val) := by
  have hp : 0 < μ := Nat.zero_lt_of_lt u.isLt
  simp only [block, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range, ite_eq_left_iff, not_lt]
  intro h
  apply Eq.symm
  apply coeff_eq_zero_of_natDegree_lt
  exact (lt_of_lt_of_le (Nat.lt_succ_self _) h).trans_le
    ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_right _ _))

theorem block_sum {I : Type} [Fintype I] (u : Fin μ) (A : I → F[X]) :
    block u (∑ i, A i) = ∑ i, block u (A i) := by
  ext v
  simp only [block_coeff, finsetSum_coeff]

theorem block_sub (u : Fin μ) (p q : F[X]) :
    block u (p - q) = block u p - block u q := by
  ext v
  simp only [block_coeff, coeff_sub]

/-- Shift one exponent class to class zero. The result has zero constant term. -/
theorem shift_contract (u : Fin μ) (p : F[X]) :
    X * block u p = contract μ (p * X ^ (μ - u.val)) := by
  have hp : 0 < μ := Nat.zero_lt_of_lt u.isLt
  ext v
  rw [coeff_contract hp.ne']
  cases v with
  | zero =>
    rw [coeff_X_mul_zero, zero_mul, coeff_mul_X_pow', ite_eq_right]
    exact Nat.not_le_of_gt (Nat.sub_pos_of_lt u.isLt)
  | succ v =>
    rw [coeff_X_mul, block_coeff, Nat.succ_mul,
      show v * μ + μ = v * μ + u.val + (μ - u.val) by
        rw [add_assoc, Nat.add_sub_of_le u.isLt.le], coeff_mul_X_pow]

theorem block_factor (u : Fin μ) (a p : F[X]) :
    block u (expand F μ a * p) = a * block u p := by
  have hp : 0 < μ := Nat.zero_lt_of_lt u.isLt
  apply mul_left_cancel₀ (X_ne_zero (R := F))
  rw [shift_contract, mul_left_comm X a, shift_contract,
    show expand F μ a * p * X ^ (μ - u.val) =
      p * X ^ (μ - u.val) * expand F μ a by ring,
    contract_mul_expand hp.ne', mul_comm]

theorem block_below (u : Fin μ) (p : F[X]) (b : ℕ)
    (hp : p.degree < ↑(b * μ)) : (block u p).degree < ↑b := by
  rw [degree_lt_iff_coeff_zero]
  intro v hv
  rw [block_coeff]
  exact (degree_lt_iff_coeff_zero _ _).mp hp _ <|
    (Nat.mul_le_mul_right _ hv).trans (Nat.le_add_right _ _)

/-- Coefficient extraction can use the direct quotient P / D on every
exponent class, even for a nonzero remainder or a constant denominator. -/
theorem quotient_block (u : Fin μ) (P D Δ K : F[X])
    (hd : D.Monic) (hΔ : Δ.Monic) (hK : K * D = expand F μ Δ) :
    block u (K * P) /ₘ Δ = block u (P /ₘ D) := by
  have hp : 0 < μ := Nat.zero_lt_of_lt u.isLt
  have hn : expand F μ Δ ≠ 0 := (expand_ne_zero hp).mpr hΔ.ne_zero
  have kn : K ≠ 0 := by
    intro hz
    apply hn
    rw [← hK, hz, zero_mul]
  have small : (K * (P %ₘ D)).degree < ↑(Δ.natDegree * μ) := by
    rw [← natDegree_expand, ← degree_eq_natDegree hn, ← hK, degree_mul, degree_mul]
    exact WithBot.add_lt_add_left (degree_ne_bot.mpr kn) (degree_modByMonic_lt P hd)
  have h := (divByMonic_eq_zero_iff hΔ).mpr
    (show (block u (K * (P %ₘ D))).degree < Δ.degree by
      rw [degree_eq_natDegree hΔ.ne_zero]
      exact block_below _ _ _ small)
  rw [modByMonic_eq_sub_mul_div, mul_sub, ← mul_assoc, hK, block_sub,
    block_factor, sub_divByMonic, mul_divByMonic_cancel_left _ hΔ] at h
  exact sub_eq_zero.mp h

end ColumnSwitch.Tail
