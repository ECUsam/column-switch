import V17RowMix
import Mathlib.Tactic.Linarith

/-! Separate the coefficient average from the index average. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

variable {A B : Type} [Fintype A] [Fintype B]

def avg (f : A → ℚ) : ℚ := (∑ x, f x) / Fintype.card A

theorem indicator (P : A → Prop) (q : ℚ) :
    avg (fun x => if P x then q else 0) = prob P * q := by
  unfold avg prob
  rw [← sum_filter,sum_const,nsmul_eq_mul,div_mul_eq_mul_div]

theorem average_le (f g : A → ℚ) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_plus (f g : A → ℚ) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg,sum_add_distrib,add_div]
  rfl

theorem avg_pair (f : A × B → ℚ) : avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

theorem avg_one [Nonempty A] : avg (fun _ : A => 1) = 1 := by
  simp [avg, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

theorem prob_one [Nonempty A] (P : A → Prop) : prob P ≤ 1 := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr (card_le_univ _)

theorem blend [Nonempty A] (f : A × B → ℚ) (P Q : A → Prop)
    {u v i j : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : prob P ≤ i) (hq : prob Q ≤ j)
    (hold : ∀ x, avg (fun y => f (x,y)) ≤ 1 + (if P x then u else 0) + (if Q x then v else 0)) :
    avg f ≤ 1 + i*u + j*v := by
  rw [avg_pair]
  refine (average_le _ _ hold).trans ?_
  rw [avg_plus, avg_plus, avg_one,indicator,indicator]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp hu))
    (mul_le_mul_of_nonneg_right hq hv)

end CST2.V17Row
