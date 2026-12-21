import ExposureMap

/-! Return a scalar cap on the flat rows to the tensor coordinates,
so that the pair bound can use it without a second scalar event. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureMatrix
open Tensor ExposureSeed
set_option maxHeartbeats 1700000

variable {k len b m n Z : ℕ} {F : Type} [Field F]
  (w : Seed F b m n) (hk : k = b * 2^n) (hl : len = m * 2^n)

theorem source_mem (x : Fin k → F) (i : Fin len)
    (h : CodeProject.encode (A w hk hl) x i = 0) :
    i ∈ univ.filter fun j => CodeProject.encode (A w hk hl) x j = 0 :=
  mem_filter.mpr ⟨mem_univ _,h⟩

theorem back [DecidableEq F] (h : DenseRows.zeroCap (A w hk hl) Z) :
    ∀ x : Message F b n, x ≠ 0 → ExposureScalar.zeros (encode x w) ≤ Z := by
  intro x hx
  have hn : (input F hk).symm x ≠ 0 :=
    fun e => hx ((input F hk).symm.injective (e.trans (map_zero _).symm))
  have hc := h _ hn
  unfold ExposureScalar.zeros
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  refine le_trans (card_le_card_of_injOn (addresses hl).symm ?_
    (addresses hl).symm.injective.injOn) hc
  intro a ha
  apply source_mem w hk hl
  rw [eval,LinearEquiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact (mem_filter.mp ha).2

end CST2.ExposureMatrix
#print axioms CST2.ExposureMatrix.source_mem
#print axioms CST2.ExposureMatrix.back
