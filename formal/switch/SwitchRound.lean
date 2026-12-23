import SwitchBatch
import Mathlib.Algebra.Polynomial.Roots

/-!
# Two field elements per round

All root bounds count distinct field points with fixed prior data. These
are local statements. They do not assert independence across a transcript.
-/

noncomputable section
open Polynomial
namespace ColumnSwitch
variable {F K R : Type} [Field F] [Fintype K] [Fintype R]

theorem distinct_bound {p q : F[X]} {b : ℕ} (hp : p.natDegree ≤ b)
    (hq : q.natDegree ≤ b) (diff : p ≠ q) (S : Finset F)
    (he : ∀ z ∈ S, p.eval z = q.eval z) : S.card ≤ b := by
  classical
  have hn := sub_ne_zero.mpr diff
  have sub : S ⊆ (p - q).roots.toFinset := by
    intro z hz
    refine Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_)
    exact show eval z (p - q) = 0 by rw [eval_sub, he z hz, sub_self]
  exact (Finset.card_le_card sub).trans <| (Multiset.toFinset_card_le _).trans <|
    (card_roots' _).trans <| (natDegree_sub_le _ _).trans (max_le hp hq)

def reply (ν a b : F) : F[X] :=
  C a + X * C (ν - 2 * a - b) + X ^ 2 * C b

theorem reply_eval (ν a b z : F) :
    (reply ν a b).eval z = a + z * (ν - 2 * a - b) + z ^ 2 * b := by
  simp only [reply, eval_add, eval_mul, eval_C, eval_X, eval_pow]

theorem reply_endpoints (ν a b : F) :
    (reply ν a b).eval 0 + (reply ν a b).eval 1 = ν := by
  rw [reply_eval, reply_eval]
  ring

theorem reply_degree (ν a b : F) : (reply ν a b).natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X]; decide)
  · exact natDegree_mul_le.trans (by simp)

/-- Honest sumcheck response for arbitrary left and right slices. -/
def truth (w₀ w₁ x₀ x₁ : K → F) : F[X] :=
  reply (dot w₀ x₀ + dot w₁ x₁) (dot w₀ x₀)
    (dot (fun k ↦ w₁ k - w₀ k) (fun k ↦ x₁ k - x₀ k))

theorem fold_pairing (w₀ w₁ x₀ x₁ : K → F) (z : F) :
    (truth w₀ w₁ x₀ x₁).eval z = dot (line w₀ w₁ z) (line x₀ x₁ z) := by
  rw [truth, reply_eval]
  simp only [dot, line, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

theorem round_bound (w₀ w₁ x₀ x₁ : K → F) (ν a b : F)
    (wrong : ν ≠ dot w₀ x₀ + dot w₁ x₁) (S : Finset F)
    (he : ∀ z ∈ S, (reply ν a b).eval z = dot (line w₀ w₁ z) (line x₀ x₁ z)) :
    S.card ≤ 2 := by
  have hn : reply ν a b ≠ truth w₀ w₁ x₀ x₁ := by
    intro eq
    apply wrong
    rw [← reply_endpoints ν a b, eq, truth, reply_endpoints]
  refine distinct_bound (reply_degree _ _ _) (reply_degree _ _ _) hn S ?_
  intro z hz
  exact (he z hz).trans (fold_pairing w₀ w₁ x₀ x₁ z).symm

def curvePoly (v₀ v₁ a b : F) : F[X] :=
  C v₀ + X * C (v₁ - v₀) + X * (X - 1) * (C a + X * C b)

theorem curve_eval (v₀ v₁ a b z : F) :
    (curvePoly v₀ v₁ a b).eval z = cubic v₀ v₁ a b z := by
  simp only [curvePoly, cubic, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one]

theorem curve_degree (v₀ v₁ a b : F) : (curvePoly v₀ v₁ a b).natDegree ≤ 3 := by
  have d (x y : F) : (C x + X * C y).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have dX : (X - 1 : F[X]).natDegree ≤ 1 :=
    (natDegree_sub_le (X : F[X]) 1).trans (by simp)
  have dx : (X * (X - 1) : F[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le dX)
  exact (natDegree_add_le _ _).trans (max_le ((d _ _).trans (by decide))
    (natDegree_mul_le.trans (Nat.add_le_add dx (d a b))))

/-- For a fixed parent matrix, changing an endpoint cannot be hidden by
changing the two wire scalars at more than three distinct curve challenges. -/
theorem curve_bound (M : R → K → F) (g₀ g₁ u : R → F) (f₀ f₁ : K → F)
    (v₀ v₁ a b : F) (wrong : v₀ ≠ form M g₀ f₀ ∨ v₁ ≠ form M g₁ f₁)
    (S : Finset F) (he : ∀ z ∈ S, cubic v₀ v₁ a b z =
      dot (line f₀ f₁ z) (project M (curve g₀ g₁ u z))) : S.card ≤ 3 := by
  let p := curvePoly (form M g₀ f₀) (form M g₁ f₁) (c₂ M g₀ g₁ u f₀ f₁) (c₃ M u f₀ f₁)
  have hn : curvePoly v₀ v₁ a b ≠ p := by
    intro eq
    rcases wrong with h | h
    · apply h
      simpa [p, curve_eval, cubic] using congrArg (eval 0) eq
    · apply h
      simpa [p, curve_eval, cubic] using congrArg (eval 1) eq
  refine distinct_bound (curve_degree _ _ _ _) (curve_degree _ _ _ _) hn S ?_
  intro z hz
  rw [curve_eval, he z hz, curve_pairing, curve_eval]

end ColumnSwitch
