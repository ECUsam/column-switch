import ExposureSeed
import ExposurePair
import ExposureScalar

/-! Nonzero field scaling preserves the three coincidence tests and the
scalar zero count, for every concrete seed matrix. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureInvariant
open Tensor ExposureSeed TensorPlane
set_option maxHeartbeats 300000
set_option maxRecDepth 6000

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {b m n Z : ℕ}

theorem tensor (x : Word Bool n → V) (c : F) (a : Word Bool n) :
    TensorImage.encode (c • x) a = c • TensorImage.encode x a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,j⟩ := a
    have ht : TensorImage.child (c • x) i = c • TensorImage.child x i := by
      funext k
      cases i <;> simp [TensorImage.child,TensorGate.gate,smul_add] <;> rfl
    change TensorImage.encode (TensorImage.child (c • x) i) j = _
    rw [ht,ih]
    rfl

theorem scaled (x : Message V b n) (w : Seed F b m n) (c : F) (a : Fin m × Word Bool n) :
    encode (c • x) w a = c • encode x w a := by
  unfold encode
  rw [← tensor]
  congr 1
  funext i
  change (∑ j, w a.1 i j • c • x i j) = c • (∑ j, w a.1 i j • x i j)
  rw [smul_sum]
  exact sum_congr rfl (fun j _ => smul_comm _ _ _)

variable [DecidableEq F]

theorem scalar (x : Message F b n) (w : Seed F b m n) (c : F) (hc : c ≠ 0) :
    ExposureScalar.zeros (encode (c • x) w) = ExposureScalar.zeros (encode x w) := by
  unfold ExposureScalar.zeros
  apply sum_congr rfl
  intro a _
  rw [scaled]
  simp [smul_eq_mul,hc]

theorem invariant (z : F × F) (c : F) (hc : c ≠ 0) : score (c • z) = score z := by
  obtain ⟨x,y⟩ := z
  simp [score,Prod.smul_mk,smul_eq_mul,hc,mul_right_inj' hc]

theorem pair (x : Message (F × F) b n) (w : Seed F b m n) (c : F) (hc : c ≠ 0) :
    (∑ a, score (encode (c • x) w a)) = ∑ a, score (encode x w a) := by
  refine sum_congr rfl fun a _ => ?_
  rw [scaled,invariant _ c hc]

theorem limits (x : Message (F × F) b n) (w : Seed F b m n) (c : F) (hc : c ≠ 0)
    (h : ExposurePair.Limits (encode x w) Z) :
    ExposurePair.Limits (encode (c • x) w) Z := by
  constructor
  · simpa [scaled,Prod.smul_fst,smul_eq_mul,hc] using h.fst
  · simpa [scaled,Prod.smul_snd,smul_eq_mul,hc] using h.snd
  · simpa [scaled,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_right_inj' hc] using h.diag

end CST2.ExposureInvariant
#print axioms CST2.ExposureInvariant.tensor
#print axioms CST2.ExposureInvariant.scaled
#print axioms CST2.ExposureInvariant.scalar
#print axioms CST2.ExposureInvariant.invariant
#print axioms CST2.ExposureInvariant.pair
#print axioms CST2.ExposureInvariant.limits
