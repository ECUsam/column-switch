import ExposureTag
import Mathlib.Algebra.CharP.Basic

/-! Swift's explicit eight identity rows followed by its Cauchy
parity rows. The pole coordinates and evaluation coordinates can
coincide exactly at identity rows. All indexing starts at zero. -/
open Finset
noncomputable section
namespace CST2.ExposureSystematic
set_option maxHeartbeats 1800000
variable (F : Type) [Field F]

def pole (j : Fin 8) : F := -(j.val : F)

def point (m : ℕ) (i : Fin m) : F :=
  if i.val < 8 then -(i.val : F) else ((1 + (i.val - 8) : ℕ) : F)

def row (m : ℕ) (x : Fin 8 → F) (i : Fin m) : F :=
  if hi : i.val < 8 then x ⟨i.val,hi⟩
  else ∑ j : Fin 8, ((1 + (i.val - 8) + j.val : ℕ) : F)⁻¹ * x j

def seed (m : ℕ) : (Fin 8 → F) →ₗ[F] (Fin m → F) where
  toFun := row F m
  map_add' x y := by
    funext i
    by_cases hi : i.val < 8 <;>
      simp only [row,hi,dite_true,dite_false,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c x := by
    funext i
    by_cases hi : i.val < 8
    · simp only [row,hi,dite_true,Pi.smul_apply,RingHom.id_apply]
    simp only [row,hi,dite_false,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem identity (m : ℕ) (x : Fin 8 → F) (i : Fin m) (hi : i.val < 8) :
    seed F m x i = x ⟨i.val,hi⟩ := dite_eq_left hi

theorem parity (m : ℕ) (x : Fin 8 → F) (i : Fin m) (hi : ¬i.val < 8) :
    seed F m x i = ∑ j : Fin 8, ((1 + (i.val - 8) + j.val : ℕ) : F)⁻¹ * x j :=
  dite_eq_right hi

variable (p m : ℕ) [CharP F p]

theorem distinct (hp : 8 < p) : Function.Injective (pole F) := by
  intro i j he
  exact Fin.ext (CharP.natCast_injOn_Iio F p (lt_trans i.isLt hp) (lt_trans j.isLt hp)
    (neg_injective he))

theorem separate (h : m+8 < p) (i : Fin m) (j : Fin 8) :
    ((1 + (i.val - 8) : ℕ) : F) ≠ pole F j := by
  intro he
  rw [pole,eq_neg_iff_add_eq_zero,← Nat.cast_add] at he
  have hz : 1 + (i.val - 8) + j.val = 0 := CharP.natCast_injOn_Iio F p
    (show 1 + (i.val - 8) + j.val < p by omega) (show 0 < p by omega)
    (he.trans Nat.cast_zero.symm)
  omega

theorem injective (h : m+8 < p) : Function.Injective (point F m) := by
  intro i j he
  unfold point at he
  split_ifs at he with hi hj hj
  · exact Fin.ext (CharP.natCast_injOn_Iio F p (show i.val < p by omega)
      (show j.val < p by omega) (neg_injective he))
  · exact (separate F p m h j ⟨i.val,hi⟩ he.symm).elim
  · exact (separate F p m h i ⟨j.val,hj⟩ he).elim
  · have eq := CharP.natCast_injOn_Iio F p (show 1 + (i.val - 8) < p by omega)
      (show 1 + (j.val - 8) < p by omega) he
    exact Fin.ext (by omega)

theorem law (h : m+8 < p) (x : Fin 8 → F) (i : Fin m) (he : seed F m x i = 0) :
    (∃ j, point F m i = pole F j ∧ x j = 0) ∨
    ((∀ j, point F m i ≠ pole F j) ∧ ∑ j, (point F m i - pole F j)⁻¹ * x j = 0) := by
  by_cases hi : i.val < 8
  · exact Or.inl ⟨⟨i.val,hi⟩,ite_eq_left hi,(identity F m x i hi).symm.trans he⟩
  right
  rw [point,ite_eq_right hi]
  refine ⟨separate F p m h i,?_⟩
  rw [parity F m x i hi] at he
  simpa only [pole,sub_neg_eq_add,← Nat.cast_add] using he

end CST2.ExposureSystematic
#print axioms CST2.ExposureSystematic.identity
#print axioms CST2.ExposureSystematic.parity
#print axioms CST2.ExposureSystematic.distinct
#print axioms CST2.ExposureSystematic.separate
#print axioms CST2.ExposureSystematic.injective
#print axioms CST2.ExposureSystematic.law
