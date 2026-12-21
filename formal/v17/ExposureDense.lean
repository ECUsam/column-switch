import ExposureBad
import ExposureLocal

/-! Concrete E.2 exposures for iid dense rows. All five stochastic
fields (including the comparison) are discharged from the encoder.
The residual coordinates represent all the other public randomness. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureDense
open Tensor ExposureSeed ExposureBad ExposureLabels ExposurePairs ExposureScheme
open ExposureAssembly ExposureLocal ExposureHistory ExposureSizes SetupExposure
set_option maxHeartbeats 5100000
set_option maxRecDepth 10000

variable {Ω F E : Type} [Fintype Ω] [Fintype E] [Nonempty E]
  [Field F] [Fintype F] [DecidableEq F] {b m n : ℕ}

theorem scalarLaw (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Law F F ExposureRule.scalar (1/(Fintype.card F:ℚ)) := by
  intro W _ R z U h
  exact ExposureLocal.one R z U h

theorem pairLaw (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Law F (F × F) ExposureRule.pair (3/(Fintype.card F:ℚ)) := by
  intro W _ R z U h
  exact ExposureLocal.two R z U h

variable (e : Ω ≃ Seed F b m n × E)

def scalar (odd : (2:F) ≠ 0) (Z M : ℕ) :
    Exposure (ExposureTable.scalar (Fintype.card F) b m n Z 1 1)
      M (excess Z M (fun w => (e w).1)) := by
  let I := Scalar (Word Bool n) F b M
  let L (x : I) (j : Word Bool n) := dot (F:=F) (x.val j)
  have dim (x : I) : ∑ j, finrank F (LinearMap.range (L x j)) = M :=
    (scalar_dim x.val).trans x.property
  refine buildRows (ExposureTable.scalar (Fintype.card F) b m n Z 1 1) M
    (m:=m) odd rfl (chooseMask n (if M=1 then 1 else 2^n))
    L (fun x j => LinearMap.range (L x j)) ExposureRule.scalar (fun _ _ => rfl) dim ?_ _
    (fun i : I => zeroTest Z i.val ∘ (fun w => (e w).1)) (fun i => zeroTest Z i.val)
    (scalarCount F b n M) (zeroScale _) ?_ ?_
  · change Law F F _ (((1:ℕ):ℚ)/(Fintype.card F:ℚ))
    rw [Nat.cast_one]
    exact scalarLaw F
  · change _ ≤ ((1:ℕ):ℚ) * _
    rw [Nat.cast_one,one_mul]
    exact sum_le_sum fun i _ => (ExposureAssembly.split e (zeroTest Z i.val)).le
  · intro i w hw
    exact ExposureDetect.scalar (L i) w odd (dim i) hw

def pair (odd : (2:F) ≠ 0) (Z D M : ℕ) (hz : 2*Z ≤ D) :
    Exposure (ExposureTable.pair (Fintype.card F) b m n D)
      M (violation Z D M (fun w => (e w).1)) := by
  let I := Pair (Word Bool n) F b M
  let L (x : I) (j : Word Bool n) := dot (F:=F) (x.val j)
  have dim (x : I) : ∑ j, finrank F (LinearMap.range (L x j)) = M := x.property
  refine buildRows (ExposureTable.pair (Fintype.card F) b m n D) M
    (m:=m) odd rfl (chooseMask n (2^n)) L (fun x j => LinearMap.range (L x j))
    ExposureRule.pair (fun _ _ => rfl) dim ?_ _
    (fun i : I => scoreTest Z D i.val ∘ (fun w => (e w).1)) (fun i => scoreTest Z D i.val)
    (pairCount F b n M) (pairScale _) ?_ ?_
  · change Law F (F × F) _ (((3:ℕ):ℚ)/(Fintype.card F:ℚ))
    norm_num
    exact pairLaw F
  · change _ ≤ ((1:ℕ):ℚ) * _
    rw [Nat.cast_one,one_mul]
    exact sum_le_sum fun i _ => (ExposureAssembly.split e (scoreTest Z D i.val)).le
  · intro i w hw
    exact ExposureDetect.pair (L i) w (dim i) hz hw.1 hw.2

end CST2.ExposureDense
#print axioms CST2.ExposureDense.scalarLaw
#print axioms CST2.ExposureDense.pairLaw
