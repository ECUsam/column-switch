import LiftCore
import Mathlib.LinearAlgebra.StdBasis

/-!
Finite coordinate realization of the two observation spaces in Section 4.1.
The same coefficient vector parametrizes a functional on the extension
space and its restriction to the base alphabet, including the zero vector.
Evaluation uses the standard basis of the message space.
-/

open Module
noncomputable section
namespace CST2.Coordinates

/-- Coefficient vectors parameterize every linear observation exactly once. -/
def observer (F K B : Type) [Field F] [Field K] [Module F K] [Fintype B] :
    (B → K) ≃ ((B → F) →ₗ[F] K) :=
  ((Pi.basisFun F B).constr F (M' := K)).toEquiv

theorem observer_apply (F K B : Type) [Field F] [Field K] [Module F K] [Fintype B]
    (π : B → K) (v : B → F) : observer F K B π v = ∑ b, v b • π b := by
  change ((Pi.basisFun F B).constr F π) v = _
  simp [Basis.constr_apply_fintype]

/-- Restricting observations along coordinate inclusion is a bijection. -/
def chart (F K B : Type) [Field F] [Field K] [Algebra F K] [Fintype B] :
    Lift.Chart F K (B → F) (B → K) where
  emb := ⟨fun v b => algebraMap F K (v b), by
    intro x y h
    funext b
    exact (algebraMap F K).injective (congrFun h b)⟩
  zero := funext fun _ => map_zero (algebraMap F K)
  res := (observer K K B).symm.trans (observer F K B)
  pair := by
    intro p v
    obtain ⟨π, rfl⟩ := (observer K K B).surjective p
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, observer_apply]
    simp [Algebra.smul_def]
    rfl

variable {F K B I : Type} [Field F] [Field K] [Algebra F K] [Fintype B]

theorem chart_emb (v : B → F) :
    (chart F K B).emb v = fun b => algebraMap F K (v b) := rfl

def chartLinear (F K B : Type) [Field F] [Field K] [Algebra F K] :
    (B → F) →ₗ[F] (B → K) where
  toFun := fun v b => algebraMap F K (v b)
  map_add' := fun _ _ => funext fun _ => map_add (algebraMap F K) _ _
  map_smul' := by
    intro c v
    funext b
    simp [Algebra.smul_def]

theorem chartLinear_apply (v : B → F) :
    chartLinear F K B v = (chart F K B).emb v := rfl

theorem chart_res (π : B → K) :
    (chart F K B).res (observer K K B π) = observer F K B π :=
  congrArg (observer F K B) ((observer K K B).symm_apply_apply π)

theorem observation_dot (π : B → K) (v : B → F) :
    (chart F K B).res (observer K K B π) v =
      ∑ b, π b * algebraMap F K (v b) := by
  rw [chart_res, observer_apply]
  simp [Algebra.smul_def, mul_comm]

/-- A query with the asserted value a and the weight vector h. -/
def query (F : Type) [Field F] {K I B : Type} [Field K] [Algebra F K]
    [Fintype I] [Fintype B] (h : I → K) (a : B → K) :
    Lift.Query (chart F K B) (I → F) where
  scalar := fun f => ∑ i, h i * f (Pi.basisFun F I i)
  eval := fun X => ∑ i, h i • (chart F K B).emb (X (Pi.basisFun F I i))
  commute := by
    intro p X
    simp only [LinearMap.comp_apply, Lift.Chart.pair, map_sum, map_smul, smul_eq_mul]
  value := a

variable [Fintype I] {h : I → K} {a : B → K}

theorem query_value : (query F h a).value = a := rfl

theorem query_eval [DecidableEq I] (X : (I → F) →ₗ[F] (B → F)) :
    (query F h a).eval X = ∑ i, h i • (chart F K B).emb (X (Pi.single i 1)) := by
  simp only [query, Pi.basisFun_apply]

theorem query_scalar [DecidableEq I] (f : (I → F) →ₗ[F] K) :
    (query F h a).scalar f = ∑ i, h i * f (Pi.single i 1) := by
  simp only [query, Pi.basisFun_apply]

theorem query_eval_apply [DecidableEq I] (X : (I → F) →ₗ[F] (B → F)) (b : B) :
    (query F h a).eval X b = ∑ i, h i * algebraMap F K (X (Pi.single i 1) b) := by
  rw [query_eval]
  simp only [Finset.sum_apply, Pi.smul_apply, chart_emb, smul_eq_mul]

end CST2.Coordinates

#print axioms CST2.Coordinates.observer_apply
#print axioms CST2.Coordinates.chart_emb
#print axioms CST2.Coordinates.chartLinear_apply
#print axioms CST2.Coordinates.chart_res
#print axioms CST2.Coordinates.observation_dot
#print axioms CST2.Coordinates.query_value
#print axioms CST2.Coordinates.query_eval
#print axioms CST2.Coordinates.query_scalar
#print axioms CST2.Coordinates.query_eval_apply
