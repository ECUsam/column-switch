import BlockMoment
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Appendix D. First paired layer of the Block head. Expand over
subsets of joint zero positions before drawing independent slopes.
The only coding hypothesis is the integer count for a specified set
of seed positions. All sums exclude the zero pair of messages. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockSeed
open PairSlope PairMoment PairCondition PairJensen
set_option maxHeartbeats 650000
set_option maxRecDepth 7200

variable {F M J : Type} [Field F] [Fintype F] [Fintype J] [AddCommGroup M]
    [Module F M] [Fintype M] {w : ℚ} {b : ℕ}

omit [Fintype F] in
theorem expand_common (w : ℚ) (x y : J → F) :
    common w x y =
      ∑ S ∈ (univ : Finset J).powerset,
        if ∀ j ∈ S, x j = 0 ∧ y j = 0 then (w^2-1)^S.card else 0 := by
  let d (j : J) : ℚ := if x j = 0 ∧ y j = 0 then w^2-1 else 0
  have h (j : J) : joint w (x j) (y j) = 1 + d j := by
    unfold joint d
    split <;> ring
  unfold common
  simp only [h,prod_one_add]
  refine sum_congr rfl ?_
  intro S _
  unfold d
  rw [Finset.prod_ite_zero,prod_const]
  by_cases hS : ∀ j ∈ S, x j = 0 ∧ y j = 0 <;> simp [hS]

theorem powerset (a : ℚ) :
    (∑ S ∈ (univ : Finset J).powerset, a ^ S.card) = (1+a)^Fintype.card J := by
  have h := prod_one_add (f:=fun _ : J => a) univ
  simpa only [prod_const,card_univ] using h.symm

variable (C : M →ₗ[F] (J → F))

def zeros (S : Finset J) :=
  univ.filter fun p : M × M => p ≠ 0 ∧ ∀ j ∈ S, C p.1 j = 0 ∧ C p.2 j = 0

def Count (b : ℕ) : Prop :=
  ∀ S : Finset J, (zeros C S).card * Fintype.card F ^ (2*S.card) ≤ Fintype.card F ^ (2*b)

omit [Fintype F] in
theorem count_eq (S : Finset J) :
    (nz (M × M)).filter (fun p => ∀ j ∈ S, C p.1 j = 0 ∧ C p.2 j = 0) = zeros C S := by
  ext p
  simp [nz,zeros]

omit [Fintype F] in
theorem expand_total (w : ℚ) :
    ∑ z ∈ nz (M × M), common w (C z.1) (C z.2) =
      ∑ S ∈ (univ : Finset J).powerset, ((zeros C S).card:ℚ) * (w^2-1)^S.card := by
  simp only [expand_common]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro S _
  rw [← sum_filter,count_eq,sum_const,nsmul_eq_mul]

theorem term (hw : 1 ≤ w) (h : Count C b) (S : Finset J) :
    ((zeros C S).card:ℚ) * (w^2-1)^S.card ≤
      (Fintype.card F:ℚ)^(2*b) * ((w^2-1)/(Fintype.card F:ℚ)^2)^S.card := by
  have hq : 0 < (Fintype.card F:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 ≤ w^2 - 1 := sub_nonneg.mpr (one_le_pow₀ hw)
  have hk : ((zeros C S).card:ℚ) * (Fintype.card F:ℚ)^(2*S.card) ≤
      (Fintype.card F:ℚ)^(2*b) := by exact_mod_cast h S
  rw [div_pow,← pow_mul,← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hq _)).mpr
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hk (pow_nonneg hp _)

theorem majorant (hw : 1 ≤ w) (h : Count C b) :
    ∑ z ∈ nz (M × M), common w (C z.1) (C z.2) ≤
      (Fintype.card F:ℚ)^(2*b) * (1 + (w^2-1)/(Fintype.card F:ℚ)^2)^Fintype.card J := by
  rw [expand_total,← powerset,mul_sum]
  exact sum_le_sum (fun S _ => term C hw h S)

theorem first_layer (hw : 1 ≤ w) :
    mean (fun s : J → F => total w (expand C s)) ≤
      factor F w ^ Fintype.card J *
        ∑ z ∈ nz (M × M), common w (C z.1) (C z.2) := by
  unfold mean total
  rw [sum_comm,sum_div,mul_sum]
  exact sum_le_sum (fun z _ => fixed hw (C z.1) (C z.2))

theorem bound (hw : 1 ≤ w) (h : Count C b) :
    mean (fun s : J → F => total w (expand C s)) ≤
      factor F w ^ Fintype.card J * (Fintype.card F:ℚ)^(2*b) *
        (1 + (w^2-1)/(Fintype.card F:ℚ)^2)^Fintype.card J := by
  have hf : 0 ≤ factor F w :=
    add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hw)) (Nat.cast_nonneg _))
  rw [mul_assoc]
  exact (first_layer C hw).trans
    (mul_le_mul_of_nonneg_left (majorant C hw h) (pow_nonneg hf _))

theorem start (hw : 1 ≤ w) (h : Count C b) :
    BlockMoment.Bound (expand C) w
      (factor F w ^ Fintype.card J * (Fintype.card F:ℚ)^(2*b) *
        (1 + (w^2-1)/(Fintype.card F:ℚ)^2)^Fintype.card J) (Fintype.card J) 0 :=
  BlockMoment.seed (expand C) hw (by rw [Fintype.card_prod,Fintype.card_bool]) (bound C hw h)

end CST2.BlockSeed
#print axioms CST2.BlockSeed.expand_common
#print axioms CST2.BlockSeed.powerset
#print axioms CST2.BlockSeed.count_eq
#print axioms CST2.BlockSeed.expand_total
#print axioms CST2.BlockSeed.term
#print axioms CST2.BlockSeed.majorant
#print axioms CST2.BlockSeed.first_layer
#print axioms CST2.BlockSeed.bound
#print axioms CST2.BlockSeed.start
