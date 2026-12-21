import Filtration
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat

/-! Appendix A.4, conditional on a fixed prior history. Work on a finite
uniform sample space and use rational arithmetic throughout. An event is
retained through its decision time, including that time itself. -/

open Finset
open scoped Classical
noncomputable section
namespace CST2.Potential
open Filtration
variable {Ω : Type} [Fintype Ω]
variable (h : ℕ → Setoid Ω) (A : ℕ → Ω → Prop) (δ : ℕ → ℚ)

/-- The denominator is empty at time i+1. At later times the term vanishes. -/
def term (u i : ℕ) (x : Ω) : ℚ :=
  if u ≤ i+1 then avg (h u) (ind (A i)) x / (∏ j ∈ Ioc u (i+1), δ j) else 0

def V (u : ℕ) (x : Ω) : ℚ :=
  ∑ i ∈ ({1,2,3} : Finset ℕ), term h A δ u i x

theorem term_nonneg (hδ : ∀ j, 0 < δ j) (u i : ℕ) (x : Ω) :
    0 ≤ term h A δ u i x := by
  unfold term
  split
  · refine div_nonneg (avg_nonneg ?_) (prod_pos (fun j _ => hδ j)).le
    intro y
    unfold ind
    split <;> simp
  · exact le_rfl

theorem nonneg (hδ : ∀ j, 0 < δ j) (u : ℕ) (x : Ω) : 0 ≤ V h A δ u x :=
  sum_nonneg fun i _ => term_nonneg h A δ hδ u i x

theorem avg_div (R : Setoid Ω) (f : Ω → ℚ) (d : ℚ) (x : Ω) :
    avg R (fun y => f y / d) x = avg R f x / d := by
  unfold avg
  rw [← sum_div, div_right_comm]

theorem avg_sum (R : Setoid Ω) (s : Finset ℕ) (f : ℕ → Ω → ℚ) (x : Ω) :
    avg R (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, avg R (f i) x := by
  unfold avg
  rw [sum_comm, sum_div]

theorem split_prod (u i : ℕ) (hnext : u+1 ≤ i+1) :
    (∏ j ∈ Ioc u (i+1), δ j) = δ (u+1) * ∏ j ∈ Ioc (u+1) (i+1), δ j := by
  have hs : Ioc u (i+1) = insert (u+1) (Ioc (u+1) (i+1)) := by
    ext j
    simp only [mem_Ioc, mem_insert]
    omega
  rw [hs, prod_insert (by simp)]

/-- Equality for retained terms follows by conditioning twice. In the
dropped case, the new term is zero and the old term is nonnegative. -/
theorem term_step (refines : ∀ u, h (u+1) ≤ h u) (hδ : ∀ j, 0 < δ j)
    (u i : ℕ) (x : Ω) :
    avg (h u) (term h A δ (u+1) i) x ≤ δ (u+1) * term h A δ u i x := by
  by_cases hnext : u+1 ≤ i+1
  · have hnow : u ≤ i+1 := Nat.le_of_succ_le hnext
    unfold term
    simp only [ite_eq_left hnext, ite_eq_left hnow]
    rw [avg_div, avg_tower (refines u), split_prod δ u i hnext,
      ← mul_div_assoc, mul_div_mul_left _ _ (hδ (u+1)).ne']
  · have hz : term h A δ (u+1) i = fun _ => 0 := by
      funext y
      exact ite_eq_right hnext
    rw [hz, avg_const]
    exact mul_nonneg (hδ (u+1)).le (term_nonneg h A δ hδ u i x)

theorem tower (refines : ∀ u, h (u+1) ≤ h u) (hδ : ∀ j, 0 < δ j)
    (u : ℕ) (x : Ω) :
    avg (h u) (V h A δ (u+1)) x ≤ δ (u+1) * V h A δ u x := by
  unfold V
  rw [avg_sum, mul_sum]
  exact sum_le_sum fun i _ => term_step h A δ refines hδ u i x

/-- Pointwise conditional crossing bound at every history below one. -/
theorem crossing (refines : ∀ u, h (u+1) ≤ h u) (hδ : ∀ j, 0 < δ j)
    (u : ℕ) (x : Ω) (hlt : V h A δ u x < 1) :
    avg (h u) (ind (fun y => 1 ≤ V h A δ (u+1) y)) x ≤ δ (u+1) := by
  refine (markov (h u) (nonneg h A δ hδ (u+1)) x).trans
    ((tower h A δ refines hδ u x).trans ?_)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hlt.le (hδ (u+1)).le

/-- A realized event contributes exactly one at its decision time. -/
theorem forced (hδ : ∀ j, 0 < δ j) (i : ℕ) (x : Ω)
    (hi : i ∈ ({1,2,3} : Finset ℕ))
    (hmeas : ∀ x y, (h (i+1)).r x y → (A i x ↔ A i y)) (hx : A i x) :
    1 ≤ V h A δ (i+1) x := by
  have hterm : term h A δ (i+1) i x = 1 := by
    rw [term, ite_eq_left le_rfl, Ioc_self, prod_empty, div_one]
    exact avg_ind_eq_one fun y hy => (hmeas x y hy).mp hx
  exact hterm.symm.le.trans
    (single_le_sum (f := fun k => term h A δ (i+1) k x)
      (fun k _ => term_nonneg h A δ hδ (i+1) k x) hi)

theorem initial (hδ : ∀ j, 0 < δ j) (p : ℕ → ℚ) (x : Ω)
    (hp : ∀ i ∈ ({1,2,3} : Finset ℕ), avg (h 0) (ind (A i)) x ≤ p i) :
    V h A δ 0 x ≤ ∑ i ∈ ({1,2,3} : Finset ℕ), p i / (∏ j ∈ Ioc 0 (i+1), δ j) := by
  apply sum_le_sum
  intro i hi
  rw [term, ite_eq_left (Nat.zero_le _)]
  exact div_le_div_of_nonneg_right (hp i hi) (prod_pos (fun j _ => hδ j)).le

end CST2.Potential
#print axioms CST2.Potential.term_nonneg
#print axioms CST2.Potential.nonneg
#print axioms CST2.Potential.avg_div
#print axioms CST2.Potential.avg_sum
#print axioms CST2.Potential.split_prod
#print axioms CST2.Potential.term_step
#print axioms CST2.Potential.tower
#print axioms CST2.Potential.crossing
#print axioms CST2.Potential.forced
#print axioms CST2.Potential.initial
