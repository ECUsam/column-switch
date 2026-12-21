import V17Core
import V17KLSplit

/-! Mixtures preserve all supplied linear incidence inequalities, including
the row-dependent projection penalty. Conditioning on a positive hit
does not require positive mass on every message. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Slice
open V17KL V17Core
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

variable {X W : Type} [Fintype X] [Fintype W]

def uniform (R : Finset X) (x : X) : ℝ := if x ∈ R then 1 / R.card else 0

omit [Fintype X] in
theorem positive (R : Finset X) (x : X) : 0 ≤ uniform R x := by
  unfold uniform
  split <;> positivity

theorem expectation (R : Finset X) (g : X → ℝ) :
    (∑ x, uniform R x * g x) = (∑ x ∈ R, g x) / R.card := by
  calc
    _ = ∑ x ∈ R, (1 / (R.card : ℝ)) * g x := by
      simp only [uniform,ite_mul,zero_mul,← sum_filter]
      rw [show univ.filter (· ∈ R) = R from by ext; simp]
    _ = _ := by rw [← mul_sum]; ring

theorem mass (R : Finset X) (hr : 0 < R.card) : ∑ x, uniform R x = 1 := by
  have h := expectation R (fun _ => 1)
  simpa [hr.ne'] using h

omit [Fintype X] in
theorem mix_nonneg (R : W → Finset X) (a : W → ℝ) (ha : ∀ w, 0 ≤ a w) (x : X) :
    0 ≤ mix (fun w => uniform (R w)) a x :=
  sum_nonneg fun w _ => mul_nonneg (ha w) (positive (R w) x)

theorem counts (R : W → Finset X) (a : W → ℝ) (P : X → Prop) :
    (∑ x, if P x then mix (fun w => uniform (R w)) a x else 0) =
      ∑ w, a w * (((R w).filter P).card / (((R w).card : ℝ))) := by
  let g := fun x => (if P x then (1:ℝ) else 0)
  have h := pay_mix (fun w => uniform (R w)) a g
  have he (w : W) : pay (fun w => uniform (R w)) g w =
      ((R w).filter P).card / (((R w).card : ℝ)) := by
    rw [pay,expectation]
    simp only [g,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [he,g,mul_ite,mul_one,mul_zero] at h
  exact h.symm

theorem affine (a : W → ℝ) (ha : ∑ w, a w = 1) (z : W → ℝ) (u v : ℝ) :
    ∑ w, a w * (u + v * z w) = u + v * ∑ w, a w * z w := by
  simp only [mul_add,sum_add_distrib,← sum_mul,ha,one_mul]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun w _ => by ring

def cond (H : X → Prop) (p : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  (if H x then u x else 0) / p

theorem slice {ok : Finset X → Prop} {H : X → Prop} (fee : Finset X → ℝ)
    (R : W → Finset X) (hr : ∀ w, ok (R w)) (a : W → ℝ)
    (ha : ∀ w, 0 ≤ a w) (hs : ∑ w, a w = 1) {p : ℝ} (hp : 0 < p)
    (hit : (∑ x, if H x then mix (fun w => uniform (R w)) a x else 0) = p) :
    Slice ok H fee p (∑ w, a w * fee (R w)) (cond H p (mix (fun w => uniform (R w)) a)) := by
  let u := mix (fun w => uniform (R w)) a
  have hn : ∀ x, 0 ≤ u x := mix_nonneg R a ha
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro x
    apply div_nonneg _ hp.le
    split
    · exact hn x
    · exact le_rfl
  · unfold cond
    simp only [div_eq_mul_inv,← sum_mul,hit,mul_inv_cancel₀ hp.ne']
  · intro x h
    by_contra he
    simp [cond,he] at h
  · intro P b c t ht tests
    have upper : p * (∑ x, if P x then cond H p u x else 0) ≤
        ∑ x, if P x then u x else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : P x
      · rw [ite_eq_left hx,ite_eq_left hx,cond,mul_div_cancel₀ _ hp.ne']
        split
        · exact le_rfl
        · exact hn x
      · simp [hx]
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left upper ht).trans ?_
    unfold u
    rw [counts,mul_sum,← affine a hs (fun w => fee (R w))]
    refine sum_le_sum fun w _ => ?_
    rw [mul_left_comm,mul_div_assoc']
    exact mul_le_mul_of_nonneg_left (tests _ (hr w)) (ha w)

end CST2.V17Slice
