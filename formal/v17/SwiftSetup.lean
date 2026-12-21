import SwiftRows
import ExposureSwiftAPI
import ExposureSystematic

/-! A full concrete Swift exposure. The comparison has the exact
nonzero support labels on both sides. The virtual uniform rows are
used only to bound the sum over all labels, after that comparison. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.SwiftSetup
open Tensor ExposureSeed ExposureBad ExposureLabels ExposureScheme
open ExposureHistory ExposureSizes ExposureSwiftMatrix SwiftRows ProductAverage
set_option maxHeartbeats 3500000
set_option maxRecDepth 9200

variable {Ω F E : Type} [Fintype Ω] [Fintype E] [Nonempty E]
  [Field F] [Fintype F] [DecidableEq F] {b m n M : ℕ}

variable (L : (Fin b → F) →ₗ[F] (Fin m → F)) (e : Ω ≃ Seeds F m n × E)
    (hb : b ≤ m) (rank : ExposureTag.Full L b) (pos : 0 < b)
    (small : 2*((m+b)*M) < Fintype.card F)

include hb rank pos small in
theorem transfer (Z : ℕ) :
    (∑ x : Scalar (Word Bool n) F b M,
      prob (zeroTest Z x.val ∘ fun w => rows L (e w).1)) ≤
    2 * ∑ x : Scalar (Word Bool n) F b M,
      prob (fun z : Rows F m n => Z < ExposureScalar.zeros (encoded (ideal x.val) z)) := by
  simp only [Function.comp_def,SwiftRows.actual,SwiftRows.uniform]
  exact ExposureSwiftAPI.row_major (J:=Fin m) (R:=Word Bool n) (M:=M) L
    (by rw [Fintype.card_fin]; exact hb) rank pos
    (by rw [Fintype.card_fin]; exact small) e (tooMany Z)

omit [Fintype F] in
theorem dim (x : Scalar (Word Bool n) F b M) :
    ∑ i, finrank F (LinearMap.range (ideal x.val i)) = M :=
  (idealDim x.val).trans x.property

def exposure (odd : (2:F) ≠ 0) (Z : ℕ) (hb : b ≤ m)
    (rank : ExposureTag.Full L b) (pos : 0 < b)
    (small : 2*((m+b)*M) < Fintype.card F) :
    SetupExposure.Exposure (ExposureTable.scalar (Fintype.card F) b m n Z 2 2)
      M (excess Z M (fun w => rows L (e w).1)) := by
  let I := Scalar (Word Bool n) F b M
  let T (x : I) := ideal x.val
  refine buildRows (ExposureTable.scalar (Fintype.card F) b m n Z 2 2) M
    (m:=m) odd rfl (chooseMask n (if M=1 then 1 else 2^n))
    T (fun x j => LinearMap.range (T x j)) ExposureRule.scalar (fun _ _ => rfl) dim ?_ _
    (fun i : I => zeroTest Z i.val ∘ (fun w => rows L (e w).1))
    (fun i z => Z < ExposureScalar.zeros (encoded (T i) z))
    (scalarCount F b n M) (zeroScale _) ?_ ?_
  · change Law F F _ (((1:ℕ):ℚ)/(Fintype.card F:ℚ))
    rw [Nat.cast_one]
    exact ExposureDense.scalarLaw F
  · change _ ≤ ((2:ℕ):ℚ) * _
    rw [Nat.cast_ofNat]
    exact transfer L e hb rank pos small Z
  · intro i w hw
    exact ExposureDetect.scalar (T i) w odd (dim i) hw

end CST2.SwiftSetup
#print axioms CST2.SwiftSetup.transfer
#print axioms CST2.SwiftSetup.dim
