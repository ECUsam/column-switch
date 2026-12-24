import Joint
import Mathlib.Algebra.BigOperators.Field

/-!
Online transfer on finite sample spaces. A cell contains exactly the seeds still
consistent with the history on its own side. A fork loses the mass of its
deleted answers. On all other answers the simulated branch mass dominates
the true branch mass. The remaining budget is debited only after reaching the
fork. No fixed common depth, global transcript law or terminal coupling is given.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint

variable {X Y A : Type}

def fibre (s : Finset X) (a : X → A) (i : A) := s.filter fun x => a x = i
def wt (s : Finset X) (a : X → A) (i : A) : ℚ := (fibre s a i).card / (s.card : ℚ)
def mean (s : Finset X) (f : X → ℚ) : ℚ := (∑ x ∈ s, f x) / s.card

theorem wt_nonneg (s : Finset X) (a : X → A) (i : A) : 0 ≤ wt s a i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem wt_zero {s : Finset X} {a : X → A} {i : A} (h : ¬(fibre s a i).Nonempty) :
    wt s a i = 0 := by
  simp [wt, not_nonempty_iff_eq_empty.mp h]

theorem partition [Fintype A] (s : Finset X) (a : X → A) (f : X → ℚ) :
    mean s f = ∑ i, wt s a i * mean (fibre s a i) f := by
  have split : (∑ x ∈ s, f x) = ∑ i, ∑ x ∈ fibre s a i, f x := by
    simp only [fibre, sum_filter]
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun _ _ => by simp
  unfold mean wt
  rw [split, sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (fibre s a i).Nonempty
  · have hn : (0 : ℚ) < (fibre s a i).card := Nat.cast_pos.mpr (card_pos.mpr h)
    rw [div_mul_div_comm, mul_comm (s.card : ℚ), mul_div_mul_left _ _ hn.ne']
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem mean_le {s : Finset X} {f : X → ℚ} {c : ℚ}
    (hs : s.Nonempty) (h : ∀ x ∈ s, f x ≤ c) : mean s f ≤ c := by
  rw [mean, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hs)), mul_comm]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

theorem le_mean {s : Finset X} {f : X → ℚ} {c : ℚ}
    (hs : s.Nonempty) (h : ∀ x ∈ s, c ≤ f x) : c ≤ mean s f := by
  rw [mean, le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hs)), mul_comm]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

theorem debit {s : Finset X} (hs : s.Nonempty) (f g : X → ℚ) (c : ℚ) :
    mean s (fun x => f x + (g x - c)) = mean s (fun x => f x + g x) - c := by
  have hn : (0 : ℚ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  simp only [mean, ← add_sub_assoc, sum_sub_distrib, sum_const, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hn.ne']

/-- A stopping comparison, expressed entirely by local finite counts.
A stopped simulated cell can use S = 1. A fee is required on every
continuation of a charged fork, including immediate termination. -/
inductive Coupled (L : X → ℚ) (S : Y → ℚ) : Finset X → Finset Y → (Y → ℚ) → Prop
  | leaf {s u cost} (matchLoss : ∀ x ∈ s, ∀ y ∈ u, L x ≤ S y)
      (budget : ∀ y ∈ u, 0 ≤ cost y) : Coupled L S s u cost
  | fork {s u cost} {A : Type} [Fintype A] (a : X → A) (b : Y → A)
      (cut : Finset A) (fee : ℚ)
      (removed : ∑ i ∈ cut, wt s a i ≤ fee)
      (dom : ∀ i ∉ cut, wt s a i ≤ wt u b i)
      (budget : ∀ y ∈ u, fee ≤ cost y)
      (branches : ∀ i ∉ cut, (fibre s a i).Nonempty → (fibre u b i).Nonempty →
        Coupled L S (fibre s a i) (fibre u b i) (fun y => cost y - fee)) :
      Coupled L S s u cost

variable {L : X → ℚ} {S cost : Y → ℚ} {s : Finset X} {u : Finset Y}

theorem transferCell (h : Coupled L S s u cost)
    (left : ∀ x, L x ≤ 1) (right : ∀ y, 0 ≤ S y) (hs : s.Nonempty) (hu : u.Nonempty) :
    mean s L ≤ mean u (fun y => S y + cost y) := by
  induction h with
  | leaf matchLoss budget =>
    exact mean_le hs fun x hx => le_mean hu fun y hy =>
      (matchLoss x hx y hy).trans (le_add_of_nonneg_right (budget y hy))
  | @fork s u cost A inst a b cut fee removed dom budget _ ih =>
    let rem := fun y => S y + (cost y - fee)
    have nn (i : A) : 0 ≤ mean (fibre u b i) rem := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg fun y hy =>
        add_nonneg (right y) (sub_nonneg.mpr (budget y (mem_filter.mp hy).1))
    calc
      mean s L ≤ (∑ i ∈ cut, wt s a i) + mean u rem := by
        rw [partition s a, partition u b]
        have e : (∑ i ∈ cut, wt s a i) = ∑ i, if i ∈ cut then wt s a i else 0 := by
          rw [← sum_filter]
          simp
        rw [e, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        have hnn := mul_nonneg (wt_nonneg u b i) (nn i)
        by_cases hi : i ∈ cut
        · rw [ite_eq_left hi]
          refine le_add_of_le_of_nonneg ?_ hnn
          by_cases hl : (fibre s a i).Nonempty
          · exact mul_le_of_le_one_right (wt_nonneg s a i) (mean_le hl fun x _ => left x)
          · simp [wt_zero hl]
        · rw [ite_eq_right hi, zero_add]
          by_cases hl : (fibre s a i).Nonempty
          · by_cases hr : (fibre u b i).Nonempty
            · exact (mul_le_mul_of_nonneg_left (ih i hi hl hr hl hr) (wt_nonneg s a i)).trans
                (mul_le_mul_of_nonneg_right (dom i hi) (nn i))
            · have hw := (dom i hi).trans_eq (wt_zero hr)
              rw [le_antisymm hw (wt_nonneg s a i), zero_mul]
              exact hnn
          · rw [wt_zero hl, zero_mul]
            exact hnn
      _ ≤ fee + mean u rem := add_le_add_left removed _
      _ = _ := by rw [debit hu S cost fee, add_sub_cancel]

theorem transfer [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : Coupled L S univ univ cost) (left : ∀ x, L x ≤ 1) (right : ∀ y, 0 ≤ S y) :
    (∑ x, L x) / Fintype.card X ≤ (∑ y, (S y + cost y)) / Fintype.card Y := by
  simpa only [mean, card_univ] using transferCell h left right univ_nonempty univ_nonempty

end RationalSwitch.Joint
