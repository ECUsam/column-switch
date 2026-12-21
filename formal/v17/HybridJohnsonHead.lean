import HybridJohnsonCode
import MotherJoint

/-!
Two Bear fields. From distinct RS evaluation points, construct the
Johnson scalar premise and feed it directly into the finite adaptive
two-anchor experiment on the present columns. The table, its number of
available columns, all responses and the choice of coordinate order
are arbitrary.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridJohnson
open Tensor MotherAnchor MotherTable Coordinates CST2.Bind
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {F I : Type} [Field F] [Fintype F] [Fintype I]

theorem fits (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) :
    MotherJoint.Fits (p^2) ((p^2)^3) 65536 32768 16385 5 14 (2^40) := by
  rcases hp with rfl | rfl <;> simp only [MotherJoint.Fits,Nat.choose_two_right] <;>
    decide +kernel

variable {K C : Type} [Field K] [Algebra F K] [Fintype K] [Fintype C]

/-- Row restriction of the physical Vandermonde generator. -/
def matrix (F : Type) [Field F] (p : ℕ)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536) : I → Word Bool 14 → F :=
  generator e (fun r => root F p ^ (slot r).val)

/-- Existence of a valid pair and joint bad count on both packed alphabets.
The list bound and numerical budget have been discharged here. -/
theorem certified (e : Fin 16384 ≃ Word Bool 14)
    (slot : I ↪ Fin 65536) (p : ℕ) [CharP F p] (hp : p = 2013265921 ∨ p = 2130706433)
    (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → Word Bool 5 → F)
    (q₀ : Pair K 5 14 → Claim F K 5 14)
    (claims : Pair K 5 14 → C → Claim F K 5 14)
    (i j : Pair K 5 14 → C)
    (val val' : Pair K 5 14 → Word Bool 5 → K)
    (hi : ∀ z, claims z (i z) = query F (chi 14 z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi 14 z.2.2) (val' z)) :
    (∃ z, Valid K (matrix F p e slot) Y 32768 (2^40) z) ∧
    10^6*2^128 * (jointBad (Valid K (matrix F p e slot) Y 32768 (2^40))
      (fun z => sampleFailures (matrix F p e slot) Y 32768 (q₀ z) (claims z))).card <
        170*Fintype.card ((Pair K 5 14) × Head.Draw K C 5) := by
  have hq : 65536 < Fintype.card F := by
    rw [hf]
    rcases hp with rfl | rfl <;> decide +kernel
  have check : MotherJoint.Fits (Fintype.card F) (Fintype.card K)
      65536 32768 16385 5 14 (2^40) := by
    rw [hk,hf]
    exact fits p hp
  have hn : Fintype.card I ≤ 65536 :=
    (Fintype.card_le_of_injective _ slot.injective).trans_eq (Fintype.card_fin _)
  exact MotherJoint.certified (bear (F := F) e slot hp) (by omega) hn
    (by omega) (by decide +kernel) hk Y check q₀ claims i j val val' hi hj

end CST2.HybridJohnson
#print axioms CST2.HybridJohnson.fits
#print axioms CST2.HybridJohnson.certified
