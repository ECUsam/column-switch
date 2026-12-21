import Filtration
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Appendix C.1. Exact finite averages over all slopes. Each output
position contributes w for zero and 1 otherwise. The only average is
over a new vector of slopes, leaving both lower words fixed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PairSlope
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

variable {F J : Type} [Field F] [Fintype F] [Fintype J] {w : ℚ}

def token (w : ℚ) (x : F) := if x = 0 then w else 1

def weight (w : ℚ) (x : J → F) := ∏ j, token w (x j)

def joint (w : ℚ) (u v : F) := if u = 0 ∧ v = 0 then w*w else 1

def common (w : ℚ) (x y : J → F) := ∏ j, joint w (x j) (y j)

def factor (F : Type) [Fintype F] (w : ℚ) := 1 + 2*(w-1)/(Fintype.card F:ℚ)

def pair (x y s : J → F) : J × Bool → F :=
  fun z => if z.2 then x z.1 + s z.1 * y z.1 else x z.1 + (s z.1 + 1) * y z.1

omit [Fintype F] in
theorem by_count (x : J → F) (w : ℚ) :
    weight w x = w ^ (univ.filter fun j => x j = 0).card := by
  unfold weight token
  rw [← prod_filter,prod_const]

omit [Fintype F] in
theorem token_pos (hw : 1 ≤ w) (x : F) : 0 ≤ token w x := by
  unfold token
  split <;> linarith

omit [Fintype F] in
theorem weight_pos (hw : 1 ≤ w) (x : J → F) : 0 ≤ weight w x :=
  prod_nonneg (fun _ _ => token_pos hw _)

omit [Fintype F] in
theorem common_le (hw : 1 ≤ w) (x y : J → F) :
    common w x y ≤ weight w x * weight w y := by
  rw [common,weight,weight,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    unfold joint
    split
    · exact mul_self_nonneg _
    · exact zero_le_one
  · intro i _
    by_cases hx : x i = 0 <;> by_cases hy : y i = 0 <;> simp [joint,token,hx,hy,hw]

omit [Fintype F] in
theorem zero_left (w : ℚ) (x : J → F) : common w 0 x = weight w x * weight w x := by
  rw [common,weight,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : x i = 0 <;> simp [token,joint,h]

omit [Fintype F] in
theorem zero_right (w : ℚ) (x : J → F) : common w x 0 = weight w x * weight w x := by
  rw [common,weight,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : x i = 0 <;> simp [token,joint,h]

def step (w : ℚ) (u v s : F) := token w (u+s*v) * token w (u+(s+1)*v)

theorem two_roots (w : ℚ) (u v : F) (hv : v ≠ 0) :
    ∑ s, step w u v s = (Fintype.card F:ℚ) + 2*(w-1) := by
  let a := -u / v
  have ha (s : F) : u+s*v = 0 ↔ s = a := by
    unfold a
    rw [eq_div_iff hv,eq_neg_iff_add_eq_zero,add_comm]
  have hb (s : F) : u+(s+1)*v = 0 ↔ s = a-1 := by
    rw [ha,eq_sub_iff_add_eq]
  have hc (s : F) : step w u v s = 1 +
      (if s = a then w-1 else 0) + (if s = a-1 then w-1 else 0) := by
    unfold step token
    rw [ha,hb]
    by_cases h : s = a
    · have ne : s ≠ a-1 := by
        intro he
        have hz : a+1 = a := eq_sub_iff_add_eq.mp (h.symm.trans he)
        exact one_ne_zero (add_left_cancel (hz.trans (add_zero a).symm))
      rw [ite_eq_left h,ite_eq_right ne,ite_eq_left h,ite_eq_right ne]
      ring
    · rw [ite_eq_right h,ite_eq_right h]
      split <;> ring
  simp only [hc,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring

theorem one_pair (hw : 1 ≤ w) (u v : F) :
    ∑ s, step w u v s ≤ ((Fintype.card F:ℚ) + 2*(w-1)) * joint w u v := by
  by_cases hv : v = 0
  · subst v
    have h : token w u * token w u = joint w u 0 := by
      by_cases hu : u = 0 <;> simp [token,joint,hu]
    simp only [step,mul_zero,add_zero,h,sum_const,card_univ,nsmul_eq_mul]
    rw [← h]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_self_nonneg _)
  · rw [two_roots w u v hv]
    simp [joint,hv]

theorem independent (hw : 1 ≤ w) (x y : J → F) :
    ∑ s : J → F, weight w (pair x y s) ≤
      ((Fintype.card F:ℚ) + 2*(w-1)) ^ Fintype.card J * common w x y := by
  have h (s : J → F) : weight w (pair x y s) = ∏ j, step w (x j) (y j) (s j) := by
    rw [weight,Fintype.prod_prod_type]
    apply prod_congr rfl
    intro j _
    rw [Fintype.prod_bool]
    rfl
  simp only [h]
  rw [← Fintype.prod_sum (fun j s => step w (x j) (y j) s)]
  calc
    _ ≤ ∏ j, (((Fintype.card F:ℚ) + 2*(w-1)) * joint w (x j) (y j)) := by
      apply prod_le_prod₀
      · exact fun j _ => sum_nonneg fun s _ => mul_nonneg (token_pos hw _) (token_pos hw _)
      · exact fun j _ => one_pair hw _ _
    _ = _ := by rw [prod_mul_distrib,prod_const,card_univ]; rfl

theorem fixed (hw : 1 ≤ w) (x y : J → F) :
    (∑ s : J → F, weight w (pair x y s)) / (Fintype.card (J → F):ℚ) ≤
      factor F w ^ Fintype.card J * common w x y := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  have hq : 0 < (Fintype.card F:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (independent hw x y).trans_eq ?_
  have he : factor F w * (Fintype.card F:ℚ) = (Fintype.card F:ℚ) + 2*(w-1) := by
    rw [factor,add_mul,one_mul,div_mul_cancel₀ _ hq.ne']
  rw [Fintype.card_fun,Nat.cast_pow,mul_right_comm,← mul_pow,he]

end CST2.PairSlope
#print axioms CST2.PairSlope.by_count
#print axioms CST2.PairSlope.token_pos
#print axioms CST2.PairSlope.weight_pos
#print axioms CST2.PairSlope.common_le
#print axioms CST2.PairSlope.zero_left
#print axioms CST2.PairSlope.zero_right
#print axioms CST2.PairSlope.two_roots
#print axioms CST2.PairSlope.one_pair
#print axioms CST2.PairSlope.independent
#print axioms CST2.PairSlope.fixed
