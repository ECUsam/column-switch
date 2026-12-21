import Chart
import Residual
import Geometry

/-!
Section 4.1. Original record incidence after scalar extension.
We bound the number of directions even through a matrix whose entries
are in the challenge field. The obstruction comes from the original
nonzero residual in the base alphabet.
-/
open Module Finset CST2.Coordinates
open scoped Classical
noncomputable section
namespace CST2.RecordGeometry

variable {F I B N : Type} [Field F] [Fintype B]

/-- Embed by columns in the same order used by the query. -/
def embed (K : Type) [Field K] [Algebra F K]
    (X : (I → F) →ₗ[F] (B → F)) : I → B → K :=
  fun i => (chart F K B).emb (X (Pi.single i 1))

variable [Fintype I]

theorem embed_injective (K : Type) [Field K] [Algebra F K] :
    Function.Injective (embed (F := F) (I := I) (B := B) K) := by
  intro X Y h
  apply (Pi.basisFun F I).ext
  intro i
  simp only [Pi.basisFun_apply]
  exact (chart F K B).emb.injective (congrFun h i)

omit [Fintype B] in
/-- Any challenge-field matrix gives an F-linear map on base-field columns. -/
theorem linearize {K : Type} [Field K] [Algebra F K] (Z : I → B → K) (d : I → F) :
    (Pi.basisFun F I).constr F Z d = ∑ i, algebraMap F K (d i) • Z i := by
  funext b
  simp [Basis.constr_apply_fintype, Finset.sum_apply, Algebra.smul_def]

/-- Evaluating an embedded representative commutes with inclusion. -/
theorem eval_embed (K : Type) [Field K] [Algebra F K]
    (X : (I → F) →ₗ[F] (B → F)) (d : I → F) :
    (∑ i, algebraMap F K (d i) • embed K X i) = chartLinear F K B (X d) := by
  have he : (Pi.basisFun F I).constr F (embed K X) = (chartLinear F K B).comp X := by
    apply (Pi.basisFun F I).ext
    intro i
    rw [Basis.constr_basis]
    simp only [embed, LinearMap.comp_apply, Pi.basisFun_apply, chartLinear_apply]
  rw [← linearize, he, LinearMap.comp_apply]

variable [Fintype N] [Fintype F] {D : N → I → F} {T L : ℕ}

/-- Original incidence is bounded by the number of available positions.
No bound on the number of records sharing a given direction is needed. -/
theorem cap (K : Type) [Field K] [Algebra F K]
    (hL : ListBound F D T L) (hq : L < Fintype.card F) (Y : N → B → F) :
    ∀ Z, (((Lift.recordsOne (chart F K B) D Y T).filter fun s =>
      Geometry.orig (fun s => embed K (Lift.rep F D Y s))
        (Lift.direction (chart F K B) D Y) s Z).image
        (Lift.direction (chart F K B) D Y)).card ≤ Fintype.card N := by
  apply Geometry.cap_linear _ _ _ (fun _ hs => Residual.direction_rank hs)
    (fun j => chartLinear F K B (Y j)) (fun j i => algebraMap F K (D j i)) id
  · intro s hs j hj
    rw [eval_embed]
    exact Residual.extended_residual hL hq hs hj (chartLinear F K B) chartLinear_apply
  · intro s hs Z
    obtain ⟨j,hj,hne⟩ := Residual.obstruction hs (chartLinear F K B)
      (chart F K B).emb.injective ((Pi.basisFun F I).constr F Z)
    refine ⟨j,hj,?_⟩
    rw [← linearize]
    exact hne

end CST2.RecordGeometry

#print axioms CST2.RecordGeometry.embed_injective
#print axioms CST2.RecordGeometry.linearize
#print axioms CST2.RecordGeometry.eval_embed
#print axioms CST2.RecordGeometry.cap
