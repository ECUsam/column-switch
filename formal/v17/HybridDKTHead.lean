import HybridDKTBridge
import MotherJoint

/-! The two-anchor head can be closed either with a scalar proof for
this field or by specializing the general DKT statement. The second
route keeps the cited paper theorem visible as an explicit argument. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridDKT
open Tensor MotherAnchor MotherTable Coordinates CST2.Bind
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {F I K C : Type} [Field F] [Fintype F] [Fintype I]
  [Field K] [Algebra F K] [Fintype K] [Fintype C]
  {p : ℕ} [CharP F p]

def matrix (F : Type) [Field F] {p : ℕ} [CharP F p]
    (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536) :
    I → Word Bool 14 → F :=
  HybridJohnson.generator e (fun i => points F hp (slot i))

/-- Joint bound for an arbitrary visible subset of the full RS subgroup.
The exponent order e is a choice of coordinate naming, fixed before the
experiment. The supplied scalar statement is independent of the anchors. -/
theorem from_scalar (h : Scalar F 65536 16384 30920 8999889007802)
    (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536)
    (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → Word Bool 5 → F)
    (q₀ : Pair K 5 14 → Claim F K 5 14)
    (claims : Pair K 5 14 → C → Claim F K 5 14)
    (i j : Pair K 5 14 → C)
    (val val' : Pair K 5 14 → Word Bool 5 → K)
    (hi : ∀ z, claims z (i z) = query F (chi 14 z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi 14 z.2.2) (val' z)) :
    (∃ z, Valid K (matrix F hp e slot) Y 30920 (2^40) z) ∧
    10^6*2^128 * (jointBad (Valid K (matrix F hp e slot) Y 30920 (2^40))
      (fun z => sampleFailures (matrix F hp e slot) Y 30920 (q₀ z) (claims z))).card <
        170*Fintype.card ((Pair K 5 14) × Head.Draw K C 5) := by
  have hq : 8999889007802 < Fintype.card F := by
    rw [hf]
    rcases hp with rfl | rfl <;> decide +kernel
  have check : MotherJoint.Fits (Fintype.card F) (Fintype.card K)
      65536 30920 8999889007802 5 14 (2^40) := by
    rw [hk,hf]
    exact MotherJoint.six p MotherBudget.hybrid hp (Or.inr (Or.inr rfl))
  have hn := (Fintype.card_le_of_injective _ slot.injective).trans_eq (Fintype.card_fin _)
  have hL := list_on_slots h (by decide +kernel) e (points F hp) slot
  exact MotherJoint.certified hL hq hn (by omega) (by decide +kernel)
    hk Y check q₀ claims i j val val' hi hj

theorem certified (h : FirstOrder51 F)
    (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536)
    (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → Word Bool 5 → F)
    (q₀ : Pair K 5 14 → Claim F K 5 14)
    (claims : Pair K 5 14 → C → Claim F K 5 14)
    (i j : Pair K 5 14 → C)
    (val val' : Pair K 5 14 → Word Bool 5 → K)
    (hi : ∀ z, claims z (i z) = query F (chi 14 z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi 14 z.2.2) (val' z)) :
    (∃ z, Valid K (matrix F hp e slot) Y 30920 (2^40) z) ∧
    10^6*2^128 * (jointBad (Valid K (matrix F hp e slot) Y 30920 (2^40))
      (fun z => sampleFailures (matrix F hp e slot) Y 30920 (q₀ z) (claims z))).card <
        170*Fintype.card ((Pair K 5 14) × Head.Draw K C 5) :=
  from_scalar (scalar h hp) hp e slot hf hk Y q₀ claims i j val val' hi hj

end CST2.HybridDKT
#print axioms CST2.HybridDKT.from_scalar
#print axioms CST2.HybridDKT.certified
