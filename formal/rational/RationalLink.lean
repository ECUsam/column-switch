import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-!
# The binding step of the rational tail

All coefficients live in the challenge field after the base-field embedding.
The monic common denominator Δ and the cleared components A are fixed before
the final evaluation point. No hypothesis excludes roots of Δ.
-/

noncomputable section
open Polynomial
namespace ColumnSwitch.Tail

variable {F I U : Type} [Field F] [Fintype I] [Fintype U]

/-- Two representations satisfying the same registered equations determine
the same cross-products. The denominators need not be nonzero at any
particular position. -/
theorem cross_product {J : Type} [Fintype J] (α : J → F) (hα : Function.Injective α)
    (v : J → F) (p q d e : F[X])
    (hp : ∀ j, p.eval (α j) = d.eval (α j) * v j)
    (hq : ∀ j, q.eval (α j) = e.eval (α j) * v j)
    (hpe : p.natDegree + e.natDegree < Fintype.card J)
    (hqd : q.natDegree + d.natDegree < Fintype.card J) :
    p * e = q * d := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hα
  · intro j
    rw [eval_sub, eval_mul, eval_mul, hp, hq]
    ring
  · exact (natDegree_sub_le _ _).trans_lt <| max_lt
      (natDegree_mul_le.trans_lt hpe) (natDegree_mul_le.trans_lt hqd)

/-- The joint accepted columns give a polynomial identity. B i stands for
the multiplier Lᵢ(X^μ) with the substitution already performed. -/
theorem joint_columns {J : Type} [Fintype J] (α : J → F) (hα : Function.Injective α)
    (v : I → J → F) (p B : I → F[X]) (d g : F[X]) (b : ℕ)
    (hp : ∀ i j, (p i).eval (α j) = d.eval (α j) * v i j)
    (hg : ∀ j, g.eval (α j) = ∑ i, (B i).eval (α j) * v i j)
    (hdg : d.natDegree + g.natDegree ≤ b)
    (hB : ∀ i, (B i).natDegree + (p i).natDegree ≤ b)
    (hsize : b < Fintype.card J) :
    d * g = ∑ i, B i * p i := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hα
  · intro j
    rw [eval_sub, eval_mul, hg, eval_finsetSum, Finset.mul_sum]
    apply sub_eq_zero.mpr
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [eval_mul, hp]
    ring
  · refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans hdg) ?_)) hsize
    exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_mul_le.trans (hB i)

/-- All arguments of this residual are fixed before ζ, including the claimed h. -/
def residual (Δ h : F[X]) (A : I → U → F[X]) (y : I → F) (θ : U → F) : F[X] :=
  Δ * h - ∑ u, ∑ i, C (θ u * y i) * A i u

/-- Existence allows the multipliers L and the second response G to be
chosen separately for every challenge. The first conjunct is the polynomial
identity after denominator clearing and splitting by exponent class. -/
def Opens (Δ h : F[X]) (A : I → U → F[X]) (y : I → F) (θ : U → F) (ζ : F) : Prop :=
  ∃ (L : I → F[X]) (G : U → F[X]),
    (∀ u, Δ * G u = ∑ i, L i * A i u) ∧
    (∀ i, (L i).eval ζ = y i) ∧
    h.eval ζ = ∑ u, θ u * (G u).eval ζ

/-- Each coefficient of the folded polynomial part, before truncation. -/
def read (Δ : F[X]) (A : I → U → F[X]) (y : I → F) (θ : U → F) (v : ℕ) : F :=
  ∑ u, ∑ i, (θ u * y i) * ((A i u) /ₘ Δ).coeff v

theorem opens_root {Δ h : F[X]} {A : I → U → F[X]} {y : I → F} {θ : U → F}
    {ζ : F} (ok : Opens Δ h A y θ ζ) :
    (residual Δ h A y θ).eval ζ = 0 := by
  obtain ⟨L, G, clear, lift, link⟩ := ok
  rw [residual, eval_sub, eval_mul, link, eval_finsetSum, Finset.mul_sum]
  apply sub_eq_zero.mpr
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [mul_left_comm, ← eval_mul, clear, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [eval_mul, lift, eval_mul, eval_C, mul_assoc]

/-- A zero residual recovers all quotient coefficients. No cancellation at ζ
is used. Division by the fixed monic polynomial is an F-linear operation. -/
theorem zero_read {Δ h : F[X]} (hd : Δ.Monic) {A : I → U → F[X]}
    {y : I → F} {θ : U → F} (hz : residual Δ h A y θ = 0) (v : ℕ) :
    h.coeff v = read Δ A y θ v := by
  have e := congrArg (divByMonicHom Δ) (sub_eq_zero.mp hz)
  simp only [map_sum, C_mul', map_smul, divByMonicHom_apply,
    mul_divByMonic_cancel_left _ hd] at e
  rw [e]
  simp only [read, finsetSum_coeff, smul_eq_C_mul, coeff_C_mul]

theorem degree_bound (Δ h : F[X]) (A : I → U → F[X]) (y : I → F) (θ : U → F)
    (b : ℕ) (dh : Δ.natDegree + h.natDegree ≤ b)
    (da : ∀ i u, (A i u).natDegree ≤ b) :
    (residual Δ h A y θ).natDegree ≤ b := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans dh) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun u _ ↦
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_le _ _).trans (da i u)

/-- On any challenge set, an incorrect low coefficient allows at most b
distinct accepting challenges. In the paper b = H + r - 1. -/
theorem binding (Δ h : F[X]) (hd : Δ.Monic) (A : I → U → F[X])
    (y : I → F) (θ : U → F) (b H : ℕ)
    (dh : Δ.natDegree + h.natDegree ≤ b) (da : ∀ i u, (A i u).natDegree ≤ b)
    (bad : ∃ v < H, h.coeff v ≠ read Δ A y θ v)
    (S : Finset F) (ok : ∀ ζ ∈ S, Opens Δ h A y θ ζ) : S.card ≤ b := by
  classical
  have hn : residual Δ h A y θ ≠ 0 := by
    obtain ⟨v, _, wrong⟩ := bad
    exact fun hz ↦ wrong (zero_read hd hz v)
  have sub : S ⊆ (residual Δ h A y θ).roots.toFinset := by
    intro ζ hζ
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (opens_root (ok ζ hζ)))
  exact (Finset.card_le_card sub).trans <| (Multiset.toFinset_card_le _).trans <|
    (card_roots' _).trans (degree_bound _ _ _ _ _ _ dh da)

end ColumnSwitch.Tail
