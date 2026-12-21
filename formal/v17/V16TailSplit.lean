import V16TailWords

/-! Split a finite word tape at its current cursor. The failure
probability of the continuation may depend on the first word. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16TailSplit
open ProductAverage LimbSampling LimbProduct V16TailWords
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400

variable {W X : Type} [Fintype W] [Nonempty W]

def fail (n : ℕ) (s : Program W X) : ℚ :=
  prob (fun w => run n s w = none)

theorem unit (n : ℕ) (s : Program W X) : fail n s ≤ 1 := by
  have hp : (0:ℚ) < Fintype.card (Fin n → W) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr (card_le_univ _)

omit [Nonempty W] in
theorem next (n : ℕ) (s : Program W X) :
    fail (n+1) s = mean (fun u => fail n (advance s u)) := by
  let A := fun z : W × (Fin n → W) => run n (advance s z.1) z.2 = none
  rw [fail,← mean_indicator]
  change mean (fun w => Filtration.ind A (splitHead W n w)) = _
  rw [mean_reindex,mean_pair]
  exact congrArg mean (funext fun u =>
    mean_indicator (fun v : Fin n → W => run n (advance s u) v = none))

theorem branches (f : W → ℚ) (P : W → Prop) {a b : ℚ} (ha : 0 ≤ a)
    (yes : ∀ u, P u → f u ≤ b) (no : ∀ u, ¬ P u → f u ≤ a) :
    mean f ≤ a + prob P * b := by
  refine (mean_mono (g := fun u => a + Filtration.ind P u * b) ?_).trans_eq ?_
  · intro u
    by_cases h : P u
    · simp only [Filtration.ind,ite_eq_left h,one_mul]
      exact (yes u h).trans (le_add_of_nonneg_left ha)
    · simpa only [Filtration.ind,ite_eq_right h,zero_mul,add_zero] using no u h
  rw [← mean_indicator P]
  conv => rhs; lhs; rw [← mean_const (X:=W) a]
  unfold mean
  rw [sum_add_distrib,← sum_mul,add_div,mul_div_right_comm]

theorem refusal {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    prob (fun w => (limb hp).read w = none) ≤ 1/16 := by
  have he : @filter _ (fun w => (limb hp).read w = none)
      (fun _ => Classical.propDecidable _) univ = HybridLocalSetup.refused p := by
    ext w
    simp only [mem_filter,mem_univ,true_and]
    exact (HybridLocalSetup.masked p hp w).symm
  rw [prob,he]
  have hpos : (0:ℚ) < Fintype.card Word := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ hpos (by decide +kernel),one_mul,mul_comm,← Nat.cast_ofNat
      (n:=16) (R:=ℚ),← Nat.cast_mul,Nat.cast_le]
  exact HybridLocalSetup.small p hp

end CST2.V16TailSplit
