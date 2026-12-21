import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! Free reply columns for the three fits in Appendix A.3. The coefficients
are chosen once for each whole reply. The challenge is quantified last. -/
open Polynomial
namespace CST2.Normalize
set_option maxHeartbeats 650000
variable {E : Type} [Field E]

/-- For the first fold subtract tν and divide by t(1−t) only off the endpoints.
The rational column has coefficient p(0). The linear coefficient cancels. -/
theorem quartic (p : E[X]) (ν : E) (hd : p.natDegree ≤ 4) (he : p.eval 0 + p.eval 1 = ν) :
    ∃ g : Fin 4 → E, ∀ t : E, t ≠ 0 → t ≠ 1 →
      (p.eval t - t*ν)/(t*(1-t)) =
        g 0 + g 1*t + g 2*t^2 + g 3*((1-2*t)/(t*(1-t))) := by
  have expand (t : E) : p.eval t = p.coeff 0 + p.coeff 1*t + p.coeff 2*t^2 +
      p.coeff 3*t^3 + p.coeff 4*t^4 := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 5) (by omega)]
    simp [Finset.sum_range_succ]
  let g : Fin 4 → E :=
    [-p.coeff 2 - p.coeff 3 - p.coeff 4, -p.coeff 3 - p.coeff 4, -p.coeff 4, p.coeff 0].get
  refine ⟨g, ?_⟩
  intro t h0 h1
  have hne : t*(1-t) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1.symm)
  apply (div_eq_iff hne).mpr
  rw [add_mul, mul_assoc (g 3), div_mul_cancel₀ _ hne, ← he, expand, expand, expand]
  change _ = (-p.coeff 2 - p.coeff 3 - p.coeff 4 + (-p.coeff 3 - p.coeff 4)*t +
    (-p.coeff 4)*t^2)*(t*(1-t)) + p.coeff 0*(1-2*t)
  ring

/-- In later folds the entire quadratic is free. -/
theorem quadratic (p : E[X]) (hd : p.natDegree ≤ 2) :
    ∃ g : Fin 4 → E, ∀ t : E, p.eval t = g 0 + g 1*t + g 2*t^2 := by
  refine ⟨fun i => p.coeff i.val, ?_⟩
  intro t
  change p.eval t = p.coeff 0 + p.coeff 1*t + p.coeff 2*t^2
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]

end CST2.Normalize
#print axioms CST2.Normalize.quartic
#print axioms CST2.Normalize.quadratic
