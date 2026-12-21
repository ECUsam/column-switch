import ExposureTag
import CodeRS

/-! Swift's identity and Cauchy rows. Clearing the common denominator
produces a polynomial of degree below b. At a pole its value recovers
the corresponding message coordinate up to a nonzero factor. -/
open Finset Polynomial
noncomputable section
namespace CST2.ExposureCauchy
set_option maxHeartbeats 2500000

variable {F : Type} [Field F] {b m : ℕ}

def poly (p x : Fin b → F) : F[X] :=
  ∑ i, C (x i) * ∏ j ∈ univ.erase i, (X - C (p j))

theorem degree (p x : Fin b → F) (hb : 0 < b) : (poly p x).natDegree < b := by
  apply Nat.lt_of_le_sub_one hb
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp [card_erase_of_mem]

theorem evaluation (p x : Fin b → F) (z : F) :
    (poly p x).eval z = ∑ i, x i * ∏ j ∈ univ.erase i, (z - p j) := by
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X]

theorem pole (p x : Fin b → F) (i : Fin b) :
    (poly p x).eval (p i) = x i * ∏ j ∈ univ.erase i, (p i - p j) := by
  rw [evaluation]
  apply sum_eq_single_of_mem i (mem_univ _)
  intro j _ hji
  have h : i ∈ univ.erase j := mem_erase.mpr ⟨Ne.symm hji,mem_univ _⟩
  rw [prod_eq_zero h (sub_self (p i)),mul_zero]

theorem pole_zero (p x : Fin b → F) (i : Fin b) (hi : x i = 0) :
    (poly p x).eval (p i) = 0 := by
  rw [pole,hi,zero_mul]

theorem clearing (p x : Fin b → F) (z : F) (hz : ∀ i, z ≠ p i) :
    (poly p x).eval z = (∑ i, (z - p i)⁻¹ * x i) * ∏ i, (z - p i) := by
  rw [evaluation,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ (fun j => z - p j) (mem_univ i),
      ← mul_assoc, mul_comm _ (x i), mul_assoc (x i),
      inv_mul_cancel₀ (sub_ne_zero.mpr (hz i)),mul_one]

theorem off_zero (p x : Fin b → F) (z : F) (hz : ∀ i, z ≠ p i)
    (h : ∑ i, (z - p i)⁻¹ * x i = 0) : (poly p x).eval z = 0 := by
  rw [clearing p x z hz,h,zero_mul]

theorem recover (p : Fin b → F) (hp : Function.Injective p) (x : Fin b → F)
    (h : poly p x = 0) : x = 0 := by
  funext i
  have hn : (∏ j ∈ univ.erase i, (p i - p j)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
    exact fun he => (mem_erase.mp hj).1 (hp he.symm)
  have he := pole p x i
  rw [h,eval_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hn

theorem full (p : Fin b → F) (a : Fin m → F)
    (hp : Function.Injective p) (ha : Function.Injective a) (hb : 0 < b)
    (E : (Fin b → F) →ₗ[F] (Fin m → F))
    (law : ∀ x i, E x i = 0 →
      (∃ j, a i = p j ∧ x j = 0) ∨
      ((∀ j, a i ≠ p j) ∧ ∑ j, (a i - p j)⁻¹ * x j = 0)) :
    ExposureTag.Full E b := by
  intro B hB x hx
  apply recover p hp
  by_contra hne
  have same (i : Fin m) (hi : i ∈ B) : (poly p x).eval (a i) = (0 : F[X]).eval (a i) := by
    rw [eval_zero]
    rcases law x i (hx i hi) with ⟨j,hj,hxj⟩ | ⟨hz,hzero⟩
    · rw [hj,pole_zero p x j hxj]
    · exact off_zero p x _ hz hzero
  have h := CodeRS.root_cap a ha B hne (Nat.le_sub_one_of_lt (degree p x hb))
    (by simp) same
  exact (Nat.ne_of_lt (Nat.lt_of_le_sub_one hb h)) hB

end CST2.ExposureCauchy
#print axioms CST2.ExposureCauchy.degree
#print axioms CST2.ExposureCauchy.evaluation
#print axioms CST2.ExposureCauchy.pole
#print axioms CST2.ExposureCauchy.pole_zero
#print axioms CST2.ExposureCauchy.clearing
#print axioms CST2.ExposureCauchy.off_zero
#print axioms CST2.ExposureCauchy.recover
#print axioms CST2.ExposureCauchy.full
