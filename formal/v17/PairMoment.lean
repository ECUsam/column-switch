import PairSlope
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Torsion.Free

/-! Appendix C.1. Summing the joint-zero majorant over all pairs of
input words. The same fixed linear map is used on both halves.
The cases with a zero half use whole nonzero scalar orbits. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PairMoment
open PairSlope
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200

def nz (A : Type) [Zero A] [Fintype A] := (univ : Finset A).erase 0

variable {F M J : Type} [Field F] [Fintype F] [Fintype J] [AddCommGroup M]
    [Module F M] [Fintype M] {w : ℚ}

def total {N I : Type} [Zero N] [Fintype N] [Fintype I] (w : ℚ) (C : N → I → F) :=
  ∑ x ∈ nz N, weight w (C x)

theorem isolate {A : Type} [Zero A] [Fintype A] (f : A → ℚ) :
    (∑ x, f x) = (∑ x ∈ nz A, f x) + f 0 :=
  (sum_erase_add _ f (mem_univ _)).symm

theorem split_sum (f : M × M → ℚ) :
    ∑ z ∈ nz (M × M), f z =
      (∑ x ∈ nz M, ∑ y ∈ nz M, f (x,y)) +
      (∑ x ∈ nz M, f (x,0)) + ∑ y ∈ nz M, f (0,y) := by
  have hs (g : M → ℚ) : (∑ x, g x) = (∑ x ∈ nz M, g x) + g 0 :=
    (sum_erase_add _ g (mem_univ _)).symm
  have he : (∑ z, f z) = (∑ z ∈ nz (M × M), f z) + f (0,0) :=
    isolate f
  calc
    _ = (∑ z, f z) - f (0,0) := by rw [he]; ring
    _ = _ := by
      rw [Fintype.sum_prod_type,hs]
      simp only [hs,sum_add_distrib]
      ring

variable (C : M →ₗ[F] (J → F))

omit [Fintype F] [Fintype M] in
theorem multiples (w : ℚ) (x : M) {a : F} (ha : a ≠ 0) :
    weight w (C (a • x)) = weight w (C x) := by
  rw [map_smul,weight,weight]
  apply prod_congr rfl
  intro j _
  simp [token,Pi.smul_apply,smul_eq_mul,ha]

theorem orbit (hw : 1 ≤ w) {x : M} (hx : x ≠ 0) :
    ((Fintype.card F:ℚ)-1) * weight w (C x) ≤ total w C := by
  have ha {a : F} (ha : a ≠ 0) : a • x ≠ 0 := by
    intro h
    have he := congrArg (fun z : M => a⁻¹ • z) h
    simp only [← mul_smul,inv_mul_cancel₀ ha,one_smul,smul_zero] at he
    exact hx he
  have inj : Function.Injective (fun a : F => a • x) := by
    intro a b he
    by_contra h
    apply ha (sub_ne_zero.mpr h)
    rw [sub_smul,sub_eq_zero]
    exact he
  let s := (nz F).image (fun a : F => a • x)
  have hsub : s ⊆ nz M := by
    intro z hz
    obtain ⟨a,ha₀,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨ha (mem_erase.mp ha₀).1,mem_univ _⟩
  have he : (∑ z ∈ s, weight w (C z)) = ((Fintype.card F:ℚ)-1) * weight w (C x) := by
    dsimp [s]
    rw [sum_image inj.injOn]
    calc
      _ = ∑ _a ∈ nz F, weight w (C x) :=
        sum_congr rfl (fun _ h => multiples C w x (mem_erase.mp h).1)
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,nz,card_erase_of_mem (mem_univ _),card_univ,
          Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => weight_pos hw _)

theorem squares (hw : 1 ≤ w) :
    (∑ x ∈ nz M, weight w (C x) * weight w (C x)) ≤
      total w C ^ 2 / ((Fintype.card F:ℚ) - 1) := by
  have hp : 1 < (Fintype.card F:ℚ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
  rw [sum_mul,sq]
  change _ ≤ (∑ x ∈ nz M, weight w (C x)) * total w C
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  rw [mul_assoc,mul_comm (weight w (C x)) ((Fintype.card F:ℚ) - 1)]
  exact mul_le_mul_of_nonneg_left (orbit C hw (mem_erase.mp hx).1) (weight_pos hw _)

theorem paired (hw : 1 ≤ w) :
    ∑ z ∈ nz (M × M), common w (C z.1) (C z.2) ≤
      ((Fintype.card F:ℚ) + 1) / ((Fintype.card F:ℚ) - 1) * total w C ^ 2 := by
  have hp : 1 < (Fintype.card F:ℚ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  have hd : (Fintype.card F:ℚ) - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [split_sum]
  simp only [map_zero,zero_left,zero_right]
  have h : (∑ x ∈ nz M, ∑ y ∈ nz M, common w (C x) (C y)) ≤ total w C ^ 2 := by
    rw [sq,total,sum_mul]
    apply sum_le_sum
    intro x _
    rw [mul_sum]
    exact sum_le_sum fun y _ => common_le hw (C x) (C y)
  refine (add_le_add (add_le_add h (squares C hw)) (squares C hw)).trans_eq ?_
  field_simp
  ring

/-- Both halves use the identical C. The slope assignment is the
entire random coordinate of the new layer. -/
def layer (s : J → F) (z : M × M) := pair (C z.1) (C z.2) s

theorem recurrence (hw : 1 ≤ w) :
    (∑ s : J → F, total w (layer C s)) / (Fintype.card (J → F):ℚ) ≤
      factor F w ^ Fintype.card J *
      (((Fintype.card F:ℚ) + 1) / ((Fintype.card F:ℚ) - 1)) * total w C ^ 2 := by
  have hf : 0 ≤ factor F w :=
    add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hw)) (Nat.cast_nonneg _))
  unfold total
  rw [sum_comm,sum_div,mul_assoc]
  have h := mul_le_mul_of_nonneg_left (paired C hw) (pow_nonneg hf (Fintype.card J))
  refine le_trans ?_ h
  rw [mul_sum]
  exact sum_le_sum fun z _ => fixed hw (C z.1) (C z.2)

end CST2.PairMoment
#print axioms CST2.PairMoment.isolate
#print axioms CST2.PairMoment.split_sum
#print axioms CST2.PairMoment.multiples
#print axioms CST2.PairMoment.orbit
#print axioms CST2.PairMoment.squares
#print axioms CST2.PairMoment.paired
#print axioms CST2.PairMoment.recurrence
