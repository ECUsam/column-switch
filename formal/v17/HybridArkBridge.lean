import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.FirstOrder.ListBound
import HybridArkEstimate
import HybridDKTFee

/-! Optional ArkLib client. Build the ArkLib dependency closure first.
This proof uses a finite shifted-height certificate and obtains the
Hybrid scalar premise without invoking the closed-form Theorem 5.1.
The statement on an arbitrary partial domain then follows from the
same projection interface as the paper-based proof. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace CST2.HybridArkBridge
open ReedSolomon.HiddenDerivative
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem same_rows (D A m M μ n ℓ h : ℕ) :
    firstOrderCurveShiftedRowSlotBound D A m M μ n ℓ h =
      HybridArkNumbers.firstOrderCurveShiftedRowSlotBound D A m M μ n ℓ h := by
  rfl

theorem same_columns (D A m M μ ℓ h : ℕ) :
    firstOrderCurveShiftedHeightSlotCount D A m M μ ℓ h =
      HybridArkNumbers.firstOrderCurveShiftedHeightSlotCount D A m M μ ℓ h := by
  rfl

theorem same_weight (K μ M : ℕ) :
    firstOrderListWeight K μ M = HybridArkNumbers.firstOrderListWeight K μ M := by
  induction μ generalizing M with
  | zero => rfl
  | succ μ ih =>
    cases M <;> simp only [firstOrderListWeight, HybridArkNumbers.firstOrderListWeight, ih]

/-- Discharge the numerical adapter with the imported theorem itself. -/
theorem sharp (F : Type) [Field F] : HybridArkEstimate.Sharp F := by
  intro domain received surplus hchar S hS
  have hh : firstOrderCurveShiftedRowSlotBound 16383 30920 96 43 181 65536 1 7000 <
      firstOrderCurveShiftedHeightSlotCount 16383 30920 96 43 181 1 7000 := by
    rw [same_rows, same_columns]
    exact surplus
  have h := finite_firstOrder_list_bound_of_heightSlotCount_sharp
    (D := 16383) (A := 30920) (m := 96) (M := 43) (μ := 181)
    (k := 16384) (h := 7000) (K := 16384)
    (by decide +kernel) (by decide +kernel) domain received hh
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hchar S hS
  rw [same_weight] at h
  exact h

variable {F : Type} [Field F] {p : ℕ} [CharP F p]

theorem finite (hp : p = 2013265921 ∨ p = 2130706433) :
    HybridDKT.Scalar F 65536 16384 30920 162578044189 :=
  HybridArkEstimate.finite (sharp F) hp

theorem scalar (hp : p = 2013265921 ∨ p = 2130706433) :
    HybridDKT.Scalar F 65536 16384 30920 8999889007802 :=
  HybridArkEstimate.for_hybrid (sharp F) hp

open Tensor MotherAnchor MotherTable Coordinates CST2.Bind
variable {I K C : Type} [Fintype I] [Fintype F]
  [Field K] [Algebra F K] [Fintype K] [Fintype C]

/-- Two-anchor head estimate on both production fields. No list-size
statement is a hypothesis of this theorem. -/
theorem certified (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536)
    (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → Word Bool 5 → F)
    (q₀ : Pair K 5 14 → Claim F K 5 14)
    (claims : Pair K 5 14 → C → Claim F K 5 14)
    (i j : Pair K 5 14 → C)
    (val val' : Pair K 5 14 → Word Bool 5 → K)
    (hi : ∀ z, claims z (i z) = query F (chi 14 z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi 14 z.2.2) (val' z)) :
    (∃ z, Valid K (HybridDKT.matrix F hp e slot) Y 30920 (2^40) z) ∧
    10^6*2^128 * (jointBad (Valid K (HybridDKT.matrix F hp e slot) Y 30920 (2^40))
      (fun z => sampleFailures (HybridDKT.matrix F hp e slot) Y 30920
        (q₀ z) (claims z))).card <
        170*Fintype.card ((Pair K 5 14) × Head.Draw K C 5) :=
  HybridDKT.from_scalar (scalar hp) hp e slot hf hk Y q₀ claims i j val val' hi hj

/-- Lower local charge from the actual shifted-height cap. -/
theorem certified_tight (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536)
    (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → Word Bool 5 → F)
    (q₀ : Pair K 5 14 → Claim F K 5 14)
    (claims : Pair K 5 14 → C → Claim F K 5 14)
    (i j : Pair K 5 14 → C)
    (val val' : Pair K 5 14 → Word Bool 5 → K)
    (hi : ∀ z, claims z (i z) = query F (chi 14 z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi 14 z.2.2) (val' z)) :
    (∃ z, Valid K (HybridDKT.matrix F hp e slot) Y 30920 (2^40) z) ∧
    10^9*2^128 * (jointBad (Valid K (HybridDKT.matrix F hp e slot) Y 30920 (2^40))
      (fun z => sampleFailures (HybridDKT.matrix F hp e slot) Y 30920
        (q₀ z) (claims z))).card <
        7281*Fintype.card ((Pair K 5 14) × Head.Draw K C 5) :=
  HybridDKTFee.joint .shifted (finite hp) hp e slot hf hk Y q₀ claims i j val val' hi hj

end CST2.HybridArkBridge
#print axioms CST2.HybridArkBridge.same_rows
#print axioms CST2.HybridArkBridge.same_columns
#print axioms CST2.HybridArkBridge.same_weight
#print axioms CST2.HybridArkBridge.sharp
#print axioms CST2.HybridArkBridge.finite
#print axioms CST2.HybridArkBridge.scalar
#print axioms CST2.HybridArkBridge.certified
#print axioms CST2.HybridArkBridge.certified_tight
