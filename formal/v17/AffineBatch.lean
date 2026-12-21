import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Field.Defs

/-!
Appendix A.3. Condition on every draw except the direction seeds. W can
bundle the two input weights and the scalar claim. The index I enumerates
query occurrences, so the same position may contribute several times.
All fixed coefficients, including powers of a fixed batch challenge, go
into β. Each reused seed coordinate is an E-linear functional L i.
-/
noncomputable section
namespace CST2.AffineBatch

variable {E W I : Type} [Field E] [AddCommGroup W] [Module E W] [Fintype I] {R : ℕ}

def update (w : W) (d : I → W) (β : I → E) (L : I → (Fin R → E) →ₗ[E] E)
    (z : Fin R → E) : W :=
  w + ∑ i, (β i + L i z) • d i

def base (w : W) (d : I → W) (β : I → E) : W :=
  w + ∑ i, β i • d i

def linear (d : I → W) (L : I → (Fin R → E) →ₗ[E] E) : (Fin R → E) →ₗ[E] W where
  toFun z := ∑ i, L i z • d i
  map_add' z z' := by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    change (∑ i, L i (c • z) • d i) = c • ∑ i, L i z • d i
    simp only [map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]

variable (w : W) (d : I → W) (β : I → E) (L : I → (Fin R → E) →ₗ[E] E)

theorem update_eq (z : Fin R → E) :
    update w d β L z = base w d β + linear d L z := by
  change w + (∑ i, (β i + L i z) • d i) = (w + ∑ i, β i • d i) + ∑ i, L i z • d i
  simp only [add_smul, Finset.sum_add_distrib, add_assoc]

/-- A fixed linear projection followed by a fixed shift preserves affineness. -/
theorem propagate {W' : Type} [AddCommGroup W'] [Module E W']
    (M : W →ₗ[E] W') (b : W') (z : Fin R → E) :
    M (update w d β L z) + b = (M (base w d β) + b) + M.comp (linear d L) z := by
  rw [update_eq, map_add, LinearMap.comp_apply, add_right_comm]

end CST2.AffineBatch
#print axioms CST2.AffineBatch.update_eq
#print axioms CST2.AffineBatch.propagate
