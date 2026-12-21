import TripleBalance
import Mathlib.LinearAlgebra.Prod

/-! Turning the scalar linear code into the line and score interface.
On a fixed affine line one coordinate is either constant or injective.
Translating the first symbol to zero preserves the score exactly. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DenseAffine
open TripleScore TripleBalance
set_option maxHeartbeats 1600000

variable {E M J : Type} [Field E] [AddCommGroup M] [Module E M]

def through (E : Type) [Field E] [Module E M] (x y z : M) :=
  ∃ a : E, z = x + a • (y-x)

theorem endpoints (E : Type) [Field E] [Module E M] (x y : M) :
    through E x y x ∧ through E x y y := by
  exact ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩

variable (G : M →ₗ[E] (J → E))

theorem constant (x y : M) (u : M) (hu : through E x y u)
    (v : M) (hv : through E x y v) (hne : u ≠ v)
    (j : J) (h : G u j = G v j) : G x j = G y j := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  have hab : a ≠ b := fun h => hne (by rw [h])
  simp only [map_add,map_smul,map_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h
  have he : (a-b)*(G y j-G x j) = 0 := by
    rw [sub_mul,sub_eq_zero]
    exact add_left_cancel h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab))).symm

theorem translate (a b c : E) :
    score a b c = score 0 (b-a) (c-a) := by
  have he : ((0:E)=b-a) ↔ b=a := eq_comm.trans sub_eq_zero
  simp only [score,sub_eq_zero,sub_left_inj,he]
  split_ifs <;> grind

variable [Fintype J]

theorem differences (x y z : M) :
    total G x y z =
      ∑ j : J, (3 - (({0,G (y-x) j,G (z-x) j} : Finset E).card : ℤ)) := by
  unfold total
  apply sum_congr rfl
  intro j _
  rw [map_sub,map_sub,Pi.sub_apply,Pi.sub_apply,translate,distinct_symbols]

end CST2.DenseAffine
#print axioms CST2.DenseAffine.endpoints
#print axioms CST2.DenseAffine.constant
#print axioms CST2.DenseAffine.translate
#print axioms CST2.DenseAffine.differences
