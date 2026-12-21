import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
The filtering argument in Appendix A.1. A leaf is charged to the exceptional
set whenever retaining its points does not strictly lower the potential.
No monotonicity of the potential under arbitrary restrictions is required.
-/

open Finset
open scoped Classical
noncomputable section
namespace CST2.Retain

variable {P I : Type} [Fintype I] {Z T : ℕ}

def keep (hit : I → P → Prop) (i : I) (u : Finset P) : Finset P :=
  u.filter (hit i)

omit [Fintype I] in
@[simp] theorem mem_keep {hit : I → P → Prop} {i : I} {u : Finset P} {x : P} :
    x ∈ keep hit i u ↔ x ∈ u ∧ hit i x :=
  mem_filter

def high (hit : I → P → Prop) (potential : Finset P → ℕ) (u : Finset P) : Finset I :=
  univ.filter fun i => potential u ≤ potential (keep hit i u)

@[simp] theorem mem_high {hit : I → P → Prop} {potential : Finset P → ℕ}
    {u : Finset P} {i : I} :
    i ∈ high hit potential u ↔ potential u ≤ potential (keep hit i u) := by
  simp [high]

/-- Count the incidence pairs first by point, then by leaf. -/
theorem mass (hit : I → P → Prop) (hhit : ∀ x, T ≤ (univ.filter fun i => hit i x).card)
    (u : Finset P) : T * u.card ≤ ∑ i, (keep hit i u).card := by
  calc
    _ = ∑ _x ∈ u, T := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ u, (univ.filter fun i => hit i x).card :=
      sum_le_sum (fun x _ => hhit x)
    _ = ∑ i, (keep hit i u).card := by
      simp only [keep, card_eq_sum_ones, sum_filter]
      rw [sum_comm]

/-- More than Z leaves retain more than b points if there are more than nb points.
This covers the base case of truncated potentials. -/
theorem many (hit : I → P → Prop) (hZT : Z < T) (_hT : T ≤ Fintype.card I)
    (hhit : ∀ x, T ≤ (univ.filter fun i => hit i x).card)
    (u : Finset P) (b : ℕ) (hc : Fintype.card I * b < u.card) :
    Z < (univ.filter fun i => b < (keep hit i u).card).card := by
  let A := univ.filter fun i => b < (keep hit i u).card
  by_contra h
  have hA : A.card ≤ Z := le_of_not_gt h
  have hsum : ∑ i, (keep hit i u).card ≤ ∑ i : I, (b + if i ∈ A then u.card else 0) := by
    apply sum_le_sum
    intro i hi
    by_cases ha : i ∈ A
    · rw [ite_eq_left ha]
      exact le_trans (card_filter_le _ _) (Nat.le_add_left _ _)
    · rw [ite_eq_right ha, add_zero]
      exact le_of_not_gt (fun h' => ha (mem_filter.mpr ⟨hi,h'⟩))
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, card_univ] at hsum
  simp only [nsmul_eq_mul, Nat.cast_id] at hsum
  apply (not_lt_of_ge ((mass hit hhit u).trans hsum))
  calc
    _ < u.card + Z * u.card := Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right _ hA)
    _ = (Z + 1) * u.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hZT

/-- Outside the high leaves some leaf retains a fraction at least 1/c.
The identity for c is c T = n + Z (c-1). -/
theorem step (hit : I → P → Prop) (hZT : Z < T) (hT : T ≤ Fintype.card I)
    (hhit : ∀ x, T ≤ (univ.filter fun i => hit i x).card)
    (potential : Finset P → ℕ) (u : Finset P) (hhigh : (high hit potential u).card ≤ Z)
    {c : ℚ} (hc : 1 ≤ c)
    (hcT : c * T = (Fintype.card I : ℚ) + Z * (c - 1)) :
    ∃ i, potential (keep hit i u) < potential u ∧ (u.card : ℚ) ≤ c * (keep hit i u).card := by
  let A := high hit potential u
  have hA : A.card < (univ : Finset I).card := by
    rw [card_univ]
    exact lt_of_le_of_lt hhigh (hZT.trans_le hT)
  obtain ⟨j,hj,hjA⟩ := exists_mem_notMem_of_card_lt_card hA
  by_contra hex
  have hlow : ∀ i ∉ A, c * (keep hit i u).card < (u.card : ℚ) := by
    intro i hi
    exact lt_of_not_ge (fun h => hex ⟨i, lt_of_not_ge (fun h' => hi (mem_high.mpr h')), h⟩)
  have hsum : ∑ i, c * (keep hit i u).card <
      ∑ i : I, ((u.card : ℚ) + if i ∈ A then (c - 1) * u.card else 0) := by
    apply sum_lt_sum
    · intro i _
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        calc
          _ ≤ c * (u.card : ℚ) := mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (card_filter_le _ _)) (zero_le_one.trans hc)
          _ = _ := by ring
      · rw [ite_eq_right hi, add_zero]
        exact (hlow i hi).le
    · exact ⟨j, hj, by rw [ite_eq_right hjA, add_zero]; exact hlow j hjA⟩
  rw [← mul_sum, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at hsum
  apply (not_le.mpr hsum)
  calc
    _ ≤ (Fintype.card I : ℚ) * u.card + Z * ((c - 1) * u.card) :=
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhigh)
        (mul_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg _))) _
    _ = c * (T * (u.card : ℚ)) := by rw [← mul_assoc c, hcT]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast mass hit hhit u) (zero_le_one.trans hc)

/-- Iterate a strict drop until at most B points remain. -/
theorem bound (hit : I → P → Prop) (hZT : Z < T) (hT : T ≤ Fintype.card I)
    (hhit : ∀ x, T ≤ (univ.filter fun i => hit i x).card)
    (s : Finset P) (potential : Finset P → ℕ) (B : ℕ)
    (hhigh : ∀ u ⊆ s, B < u.card → (high hit potential u).card ≤ Z) :
    (s.card : ℚ) ≤ B * (((Fintype.card I : ℚ) - Z) / (T - Z : ℚ)) ^ (potential s) := by
  let c := ((Fintype.card I : ℚ) - Z) / (T - Z : ℚ)
  have hpos : 0 < (T - Z : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hZT)
  have hc : 1 ≤ c := (one_le_div₀ hpos).mpr (sub_le_sub (Nat.cast_le.mpr hT) le_rfl)
  have hcT : c * T = (Fintype.card I : ℚ) + Z * (c - 1) := by
    have he : c * (T - Z : ℚ) = (Fintype.card I : ℚ) - Z := div_mul_cancel₀ _ hpos.ne'
    calc
      _ = c * (T - Z : ℚ) + Z * c := by ring
      _ = _ := by rw [he]; ring
  suffices ∀ d : ℕ, ∀ u ⊆ s, potential u = d → (u.card : ℚ) ≤ B * c ^ d from
    this _ s (Subset.refl _) rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u hu hd
    by_cases hb : u.card ≤ B
    · exact (Nat.cast_le.mpr hb).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (one_le_pow₀ hc))
    obtain ⟨i,hi,hsize⟩ := step hit hZT hT hhit potential u (hhigh u hu (lt_of_not_ge hb)) hc hcT
    rw [hd] at hi
    have hsub : keep hit i u ⊆ s := (filter_subset _ _).trans hu
    calc
      _ ≤ c * (keep hit i u).card := hsize
      _ ≤ c * (B * c ^ potential (keep hit i u)) :=
        mul_le_mul_of_nonneg_left (ih _ hi _ hsub rfl) (zero_le_one.trans hc)
      _ = B * c ^ (potential (keep hit i u) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hi) (Nat.cast_nonneg _)

/-- Variant with an explicit base case and a positive potential at the step. -/
theorem bound_pos (hit : I → P → Prop) (hZT : Z < T) (hT : T ≤ Fintype.card I)
    (hhit : ∀ x, T ≤ (univ.filter fun i => hit i x).card)
    (s : Finset P) (potential : Finset P → ℕ) (B : ℕ)
    (hbase : ∀ u ⊆ s, potential u = 0 → u.card ≤ B)
    (hhigh : ∀ u ⊆ s, B < u.card → 0 < potential u → (high hit potential u).card ≤ Z) :
    (s.card : ℚ) ≤ B * (((Fintype.card I : ℚ) - Z) / (T - Z : ℚ)) ^ (potential s) := by
  apply bound hit hZT hT hhit s potential B
  intro u hu hb
  exact hhigh u hu hb (Nat.pos_of_ne_zero (fun h => hb.not_ge (hbase u hu h)))

end CST2.Retain
#print axioms CST2.Retain.mem_keep
#print axioms CST2.Retain.mem_high
#print axioms CST2.Retain.mass
#print axioms CST2.Retain.many
#print axioms CST2.Retain.step
#print axioms CST2.Retain.bound
#print axioms CST2.Retain.bound_pos
