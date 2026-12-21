import ExposureInvariant
import ExposureSizes
import ExposureTable
import ExposureDetect
import GeoSetup

/-! Violation events on generated Dense16 rows. The pair event is
restricted to the three scalar caps, before taking the probability.
Its order-by-order upper bound will be unconditional. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureBad
open Tensor ExposureSeed ExposureLabels ExposurePairs ExposureTable ExposureSizes
set_option maxHeartbeats 4100000
set_option maxRecDepth 9800

variable {F Ω R : Type} [Field F] [DecidableEq F] {b n m Z D M : ℕ}

def zeroTest (Z : ℕ) (x : Message F b n) (w : Seed F b m n) :=
  Z < ExposureScalar.zeros (encode x w)

def scoreTest (Z D : ℕ) (x : Message (F × F) b n) (w : Seed F b m n) :=
  ExposurePair.Limits (encode x w) Z ∧ D < ∑ a, TensorPlane.score (encode x w a)

def excess (Z M : ℕ) (s : Ω → Seed F b m n) (w : Ω) :=
  ∃ x : Scalar (Word Bool n) F b M, x.val ≠ 0 ∧ zeroTest Z x.val (s w)

def violation (Z D M : ℕ) (s : Ω → Seed F b m n) (w : Ω) :=
  ∃ x : Pair (Word Bool n) F b M, x.val ≠ 0 ∧ scoreTest Z D x.val (s w)

variable [Fintype F]

theorem zeroScale (s : Ω → Seed F b m n) (w : Ω) (h : excess Z M s w) :
    Fintype.card F - 1 ≤ (TensorWitness.witnesses
      (indexed (fun x : Scalar (Word Bool n) F b M => zeroTest Z x.val ∘ s)) w).card := by
  apply scalar_scale (fun x a => zeroTest Z x (s a)) w h
  intro x hx c hc
  change Z < ExposureScalar.zeros (encode (c • x) (s w))
  rw [ExposureInvariant.scalar x (s w) c hc]
  exact hx

theorem pairScale (s : Ω → Seed F b m n) (w : Ω) (h : violation Z D M s w) :
    Fintype.card F - 1 ≤ (TensorWitness.witnesses
      (indexed (fun x : Pair (Word Bool n) F b M => scoreTest Z D x.val ∘ s)) w).card := by
  apply pair_scale (fun x a => scoreTest Z D x (s a)) w h
  intro x hx c hc
  refine ⟨ExposureInvariant.limits x (s w) c hc hx.1,?_⟩
  rw [ExposureInvariant.pair x (s w) c hc]
  exact hx.2

omit [Fintype F] [DecidableEq F] in
theorem rankZero (x : Message (F × F) b n) (hx : x = 0) :
    (∑ i, ExposureRank.rank (x i)) = 0 := by
  subst x
  apply sum_eq_zero
  intro i _
  rw [ExposureRank.rank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
  ext u <;> simp [dot]

theorem scalarCount (F : Type) [Field F] [Fintype F] (b n M : ℕ) :
    Fintype.card (Scalar (Word Bool n) F b M) ≤
      (2^n : ℕ).choose M * (1 * Fintype.card F ^ b)^M := by
  have h := scalar_count (Word Bool n) F b M
  rwa [TensorMask.number] at h

theorem pairCount (F : Type) [Field F] [Fintype F] (b n M : ℕ) :
    Fintype.card (Pair (Word Bool n) F b M) ≤
      (2*2^n : ℕ).choose M * ((Fintype.card F + 1) * Fintype.card F ^ b)^M := by
  have h := pair_count (Word Bool n) F b M
  rwa [TensorMask.number] at h

end CST2.ExposureBad
#print axioms CST2.ExposureBad.zeroScale
#print axioms CST2.ExposureBad.pairScale
#print axioms CST2.ExposureBad.rankZero
#print axioms CST2.ExposureBad.scalarCount
#print axioms CST2.ExposureBad.pairCount
