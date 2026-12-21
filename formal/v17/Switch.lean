import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The explicit quartic switch of Section 4.2. The variable X is formal,
even over small finite fields. The vectors are arbitrary field elements
indexed by a finite set. No independence assumption on weight updates is
needed for the identities. This does not classify all possible corrections
or bound the probability of a seed collision.
-/

noncomputable section
open Polynomial
namespace CST2.Switch

variable {E I : Type} [Field E] [Fintype I]

/-- Affine contraction of one pair in the indeterminate X. -/
def fold (a b : E) : E[X] := (1 - X) * C a + X * C b

/-- The actual inner-product polynomial, prior to coefficient extraction. -/
def reply (w₀ w₁ x₀ x₁ h₀ h₁ : I → E) : E[X] :=
  ∑ i, (fold (w₀ i) (w₁ i) + X * (1 - X) * (C (h₀ i) + X * C (h₁ i))) *
    fold (x₀ i) (x₁ i)

def inner (u v : I → E) : E := ∑ i, u i * v i

variable (w₀ w₁ x₀ x₁ h₀ h₁ : I → E)

/-- Equation (2) as an equality in the polynomial ring. -/
theorem expansion :
    reply w₀ w₁ x₀ x₁ h₀ h₁ =
      C (inner w₀ x₀) +
      C (inner w₀ (x₁ - x₀) + inner (w₁ - w₀ + h₀) x₀) * X +
      C (inner (w₁ - w₀ + h₀) (x₁ - x₀) + inner (h₁ - h₀) x₀) * X ^ 2 +
      C (inner (h₁ - h₀) (x₁ - x₀) - inner h₁ x₀) * X ^ 3 +
      C (-inner h₁ (x₁ - x₀)) * X ^ 4 := by
  simp only [reply, inner, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fold, Pi.sub_apply, Pi.add_apply, map_sub, map_add, map_mul, map_neg]
  ring

/-- Reading each of the five transmitted or reconstructed coefficients. -/
theorem coefficients :
    let g := reply w₀ w₁ x₀ x₁ h₀ h₁
    g.coeff 0 = inner w₀ x₀ ∧
    g.coeff 1 = inner w₀ (x₁ - x₀) + inner (w₁ - w₀ + h₀) x₀ ∧
    g.coeff 2 = inner (w₁ - w₀ + h₀) (x₁ - x₀) + inner (h₁ - h₀) x₀ ∧
    g.coeff 3 = inner (h₁ - h₀) (x₁ - x₀) - inner h₁ x₀ ∧
    g.coeff 4 = -inner h₁ (x₁ - x₀) := by
  simp only [expansion, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

theorem endpoints :
    (reply w₀ w₁ x₀ x₁ h₀ h₁).eval 0 + (reply w₀ w₁ x₀ x₁ h₀ h₁).eval 1 =
    inner w₀ x₀ + inner w₁ x₁ := by
  simp [reply, inner, fold, eval_finsetSum]

/-- Either update may depend on the correction vectors. -/
theorem invariant (d₀ d₁ : I → E) :
    let g := reply w₀ w₁ x₀ x₁ h₀ h₁
    let g' := reply (w₀ + d₀) (w₁ + d₁) x₀ x₁ h₀ h₁
    g'.coeff 3 = g.coeff 3 ∧ g'.coeff 4 = g.coeff 4 := by
  have ha := (coefficients w₀ w₁ x₀ x₁ h₀ h₁).2.2.2
  have hb := (coefficients (w₀ + d₀) (w₁ + d₁) x₀ x₁ h₀ h₁).2.2.2
  exact ⟨hb.1.trans ha.1.symm, hb.2.trans ha.2.symm⟩

/-- Action on one coordinate of the pair of message halves. -/
def transform (A B : E) (p : E × E) : E × E :=
  (A * p.1 - A * p.2, (B - 2 * A) * p.1 + (A - B) * p.2)

theorem readout (A B : E) :
    let g := reply w₀ w₁ x₀ x₁ h₀ h₁
    A * g.coeff 3 + B * g.coeff 4 =
      ∑ i, (h₀ i * (transform A B (x₀ i, x₁ i)).1 +
            h₁ i * (transform A B (x₀ i, x₁ i)).2) := by
  have h := (coefficients w₀ w₁ x₀ x₁ h₀ h₁).2.2.2
  simp only [h.1, h.2, inner, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [transform, Pi.sub_apply]
  ring

theorem determinant (A B : E) :
    A * (A - B) - (-A) * (B - 2 * A) = -A ^ 2 := by ring

theorem transform_injective (A B : E) (ha : A ≠ 0) :
    Function.Injective (transform A B) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ he
  have h₀ : u - v = u' - v' := by
    apply mul_left_cancel₀ ha
    simpa only [mul_sub, transform] using congrArg Prod.fst he
  have h₁ : (B - 2 * A) * u + (A - B) * v =
      (B - 2 * A) * u' + (A - B) * v' := congrArg Prod.snd he
  have hu : u = u' := by
    apply mul_left_cancel₀ ha
    calc
      A * u = (B - A) * (u - v) - ((B - 2 * A) * u + (A - B) * v) := by ring
      _ = A * u' := by rw [h₀, h₁]; ring
  rw [hu] at h₀
  refine Prod.ext hu ?_
  change v = v'
  calc
    v = u' - (u' - v) := by ring
    _ = v' := by rw [h₀]; ring

theorem diagonal_blind (B u : E) : transform 0 B (u,u) = (0,0) := by
  apply Prod.ext <;> simp [transform]

/-- For the cubic subfamily the early cubic coefficient vanishes on equal halves. -/
theorem cubic_diagonal (u : I → E) :
    (reply w₀ w₁ u u h₀ 0).coeff 3 = 0 := by
  rw [(coefficients w₀ w₁ u u h₀ 0).2.2.2.1]
  simp [inner]

/-- In the honest transcript the endpoint equation recovers the omitted coefficient. -/
theorem recover_linear :
    let g := reply w₀ w₁ x₀ x₁ h₀ h₁
    g.coeff 1 = inner w₀ x₀ + inner w₁ x₁ -
      (2 * g.coeff 0 + g.coeff 2 + g.coeff 3 + g.coeff 4) := by
  have h := endpoints w₀ w₁ x₀ x₁ h₀ h₁
  simp [expansion] at h
  obtain ⟨c₀,c₁,c₂,c₃,c₄⟩ := coefficients w₀ w₁ x₀ x₁ h₀ h₁
  dsimp only
  rw [← h,c₀,c₁,c₂,c₃,c₄]
  ring

end CST2.Switch

#print axioms CST2.Switch.expansion
#print axioms CST2.Switch.coefficients
#print axioms CST2.Switch.endpoints
#print axioms CST2.Switch.invariant
#print axioms CST2.Switch.readout
#print axioms CST2.Switch.determinant
#print axioms CST2.Switch.transform_injective
#print axioms CST2.Switch.diagonal_blind
#print axioms CST2.Switch.cubic_diagonal
#print axioms CST2.Switch.recover_linear
