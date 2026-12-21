import ExposureDiagonal
import ExposureScale

/-! Exact support normalization with abstract message alphabet. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureFiber
open ExposureTag ProductAverage ExposureDiagonal
set_option maxHeartbeats 420000
set_option maxRecDepth 3000

variable {M I J F : Type} [AddCommGroup M] [Fintype M]
  [Fintype I] [Fintype J] [Field F] [Fintype F] {b : ℕ}

theorem active (M : Type) [AddCommGroup M] [Fintype M] :
    Fintype.card (Active M) = Fintype.card M - 1 := by
  have h : (univ.filter fun x : M => x ≠ 0) = (univ : Finset M).erase 0 := by
    ext x
    simp
  unfold Active
  rw [Fintype.card_subtype,h,card_erase_of_mem (mem_univ _),card_univ]

theorem sizes (pos : 0 < b) (size : Fintype.card M = Fintype.card F ^ b)
    (small : 2*((Fintype.card J + b)*Fintype.card I) < Fintype.card F) :
    (Fintype.card F)^(b * Fintype.card I) * Fintype.card (I → J → F) ≤
      2 * Fintype.card (I → Active M) * Fintype.card (I → J → Fˣ) := by
  simp only [Fintype.card_fun,Fintype.card_units,active,size]
  apply ExposureScale.sizes _ small
  exact Nat.le_pred_of_lt
    (Nat.pow_lt_pow_left (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one) pos.ne')

variable [Module F M]

theorem transfer (E : M →ₗ[F] (J → F))
    (hb : b ≤ Fintype.card J) (rank : Full E b) (pos : 0 < b)
    (size : Fintype.card M = Fintype.card F ^ b)
    (small : 2*((Fintype.card J + b)*Fintype.card I) < Fintype.card F)
    (bad : (I → J → F) → Prop) :
    (∑ x : I → Active M, prob (fun a : I → J → Fˣ => bad (run E x a))) ≤
      2 * ∑ _x : I → Active M, prob bad :=
  ExposureScale.compare (X:=I → Active M) (A:=I → J → Fˣ)
    (fun x a => bad (run E x a)) bad _ (sizes pos size small) (tensor E hb rank bad)

abbrev labels (I M : Type) [Fintype I] [AddCommGroup M] [Fintype M] :
    Fintype (I → Active M) := inferInstance

theorem transfer_any [d : Fintype (I → Active M)] (E : M →ₗ[F] (J → F))
    (hb : b ≤ Fintype.card J) (rank : Full E b) (pos : 0 < b)
    (size : Fintype.card M = Fintype.card F ^ b)
    (small : 2*((Fintype.card J + b)*Fintype.card I) < Fintype.card F)
    (bad : (I → J → F) → Prop) :
    (∑ x : I → Active M, prob (fun a : I → J → Fˣ => bad (run E x a))) ≤
      2 * ∑ _x : I → Active M, prob bad := by
  have he : d = labels I M := Subsingleton.elim _ _
  subst d
  exact transfer E hb rank pos size small bad

end CST2.ExposureFiber
#print axioms CST2.ExposureFiber.active
#print axioms CST2.ExposureFiber.sizes
#print axioms CST2.ExposureFiber.transfer
#print axioms CST2.ExposureFiber.transfer_any
