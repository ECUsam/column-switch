import V16ParseBlock
import DualRegister

/-! Coordinate linearization of the actual packed head. The projection
and its four declarations determine the affine forms. Hidden addresses
carry zero residual and contribute neither a value nor a coefficient. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Parse
open HonestRun ReverseFold ReverseThree ReverseBatch DualTurn
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

open Coordinates FinishHead Tensor
variable {F K I : Type} [Field F] [Field K] [Algebra F K] [Fintype I]
    {a k n : ℕ}

def headFlat (F K : Type) [Field F] [Field K] [Algebra F K] (k : ℕ) :
    Twins K (k+2) ≃ Candidate F K (k+3) :=
  (halves K (k+2)).symm.toEquiv.trans (observer F K (Word Bool (k+3)))

theorem headZero : headFlat F K k (0,0) = 0 := by
  change observer F K _ ((halves K (k+2)).symm 0) = 0
  rw [map_zero]
  ext v
  simp [observer_apply]

def headRow (v : Word Bool (k+3) → F) :
    Twins K (k+2) →ₗ[K] K where
  toFun x := headFlat F K k x v
  map_add' x y := by
    simp [headFlat, observer_apply, smul_add, Finset.sum_add_distrib]
  map_smul' z x := by
    simp only [headFlat, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
      observer_apply, map_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

variable {r : DualHead.Root F K I a (k+3)} (o : DualHead.Opening r) (ad : I ↪ Fin n)

def qForm (i : Fin 4) : Twins K (k+2) →ₗ[K] K where
  toFun x := (o.q i).scalar (headFlat F K k x)
  map_add' x y := by
    simp only [DualHead.Opening.q, query]
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_add]
    exact congrArg _ (map_add (headRow (K := K) (Pi.basisFun F _ v)) x y)
  map_smul' z x := by
    simp only [DualHead.Opening.q, query, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_left_comm z]
    exact congrArg _ (map_smul (headRow (K := K) (Pi.basisFun F _ v)) z x)

def headWiring : Wiring (o.state ad) k where
  flat := headFlat F K k
  form := ∑ i, o.w.2 i • qForm o i
  row l := if h : ∃ i, ad i = l then headRow (r.D h.choose) else 0
  ν := ∑ i, o.w.2 i * Head.obs o.w (o.q i).value
  leaf l := if h : ∃ i, ad i = l then
    observer F K (Word Bool a) o.w.1 (r.Y h.choose) else 0
  delta x := by
    simp only [DualHead.Opening.state, FinishHead.state, Lift.Query.pass,
      DualHead.Opening.q₀, Lift.emptyQuery, map_zero, sub_zero, zero_add, mul_sub,
      Finset.sum_sub_distrib, neg_sub, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rfl
  residual x l := by
    simp only [DualHead.Opening.state, FinishHead.state]
    split_ifs
    · rfl
    · simp

end CST2.V16Parse

