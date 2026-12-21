import Mathlib.Order.Setoid.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Appendix A.4. A history partitions a finite uniform sample space into
equivalence classes. Refinement allows unequal numbers of continuations
in different classes. Conditional averages count individual completions.
-/

open Finset
open scoped Classical
noncomputable section
namespace CST2.Filtration

variable {Ω : Type} [Fintype Ω]

def fiber (R : Setoid Ω) (x : Ω) : Finset Ω :=
  univ.filter fun y => R.r x y

def avg (R : Setoid Ω) (f : Ω → ℚ) (x : Ω) : ℚ :=
  (∑ y ∈ fiber R x, f y) / (fiber R x).card

def ind (A : Ω → Prop) (y : Ω) : ℚ := if A y then 1 else 0

@[simp] theorem mem_fiber {R : Setoid Ω} {x y : Ω} :
    y ∈ fiber R x ↔ R.r x y := by simp [fiber]

theorem fiber_pos (R : Setoid Ω) (x : Ω) : 0 < ((fiber R x).card : ℚ) := by
  exact_mod_cast card_pos.mpr ⟨x, mem_fiber.mpr (R.refl' x)⟩

theorem fiber_eq {R : Setoid Ω} {x y : Ω} (h : R.r x y) :
    fiber R x = fiber R y := by
  ext z
  rw [mem_fiber, mem_fiber]
  exact ⟨R.trans' (R.symm' h), R.trans' h⟩

theorem avg_const (R : Setoid Ω) (c : ℚ) (x : Ω) :
    avg R (fun _ => c) x = c := by
  rw [avg, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (fiber_pos R x).ne']

theorem avg_add (R : Setoid Ω) (f g : Ω → ℚ) (x : Ω) :
    avg R (fun y => f y + g y) x = avg R f x + avg R g x := by
  rw [avg, sum_add_distrib, add_div, avg, avg]

theorem avg_mul (R : Setoid Ω) (c : ℚ) (f : Ω → ℚ) (x : Ω) :
    avg R (fun y => c * f y) x = c * avg R f x := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc, avg]

theorem avg_mono {R : Setoid Ω} {f g : Ω → ℚ} {x : Ω}
    (h : ∀ y, R.r x y → f y ≤ g y) : avg R f x ≤ avg R g x := by
  exact div_le_div_of_nonneg_right (sum_le_sum (fun y hy => h y (mem_fiber.mp hy)))
    (fiber_pos R x).le

theorem avg_nonneg {R : Setoid Ω} {f : Ω → ℚ} {x : Ω}
    (h : ∀ y, 0 ≤ f y) : 0 ≤ avg R f x := by
  exact div_nonneg (sum_nonneg fun y _ => h y) (fiber_pos R x).le

theorem avg_ind_eq_one {R : Setoid Ω} {A : Ω → Prop} {x : Ω}
    (h : ∀ y, R.r x y → A y) : avg R (ind A) x = 1 := by
  refine Eq.trans ?_ (avg_const R 1 x)
  unfold avg
  congr 1
  exact sum_congr rfl fun y hy => ite_eq_left (h y (mem_fiber.mp hy))

theorem markov (R : Setoid Ω) {f : Ω → ℚ} (h : ∀ y, 0 ≤ f y) (x : Ω) :
    avg R (ind (fun y => 1 ≤ f y)) x ≤ avg R f x := by
  apply avg_mono
  intro y _
  by_cases hy : 1 ≤ f y
  · simp [ind, hy]
  · simpa [ind, hy] using h y

theorem avg_univ (f : Ω → ℚ) (x : Ω) :
    avg ⊤ f x = (∑ y, f y) / Fintype.card Ω := by
  have he : fiber ⊤ x = univ := by
    ext y
    rw [mem_fiber]
    exact ⟨fun _ => mem_univ _, fun _ => trivial⟩
  rw [avg, he, card_univ]

theorem fiber_filter {S R : Setoid Ω} (hs : S ≤ R) {x y : Ω}
    (hy : y ∈ fiber R x) :
    (fiber R x).filter (fun z => S.r y z) = fiber S y := by
  ext z
  rw [mem_filter, mem_fiber, mem_fiber]
  exact ⟨And.right, fun hz => ⟨R.trans' (mem_fiber.mp hy) (hs hz), hz⟩⟩

/-- Sum first over a finer class and then over all histories in the
coarser class. Each completion is divided by its own finer class size
and counted exactly that many times. -/
theorem avg_tower {S R : Setoid Ω} (hs : S ≤ R) (f : Ω → ℚ) (x : Ω) :
    avg R (avg S f) x = avg R f x := by
  let w := fun z => f z / (fiber S z).card
  have block (y : Ω) (hy : y ∈ fiber R x) :
      avg S f y = ∑ z ∈ fiber R x, if S.r z y then w z else 0 := by
    rw [avg, Finset.sum_div, ← fiber_filter hs hy, sum_filter]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases h : S.r y z
    · rw [ite_eq_left h, ite_eq_left (S.symm' h), fiber_filter hs hy, fiber_eq h]
    · rw [ite_eq_right h, ite_eq_right (mt S.symm' h)]
  rw [avg, sum_congr rfl block, sum_comm, avg]
  congr 1
  refine sum_congr rfl (fun z hz => ?_)
  rw [← sum_filter, fiber_filter hs hz, sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (fiber_pos S z).ne'

end CST2.Filtration

#print axioms CST2.Filtration.mem_fiber
#print axioms CST2.Filtration.fiber_pos
#print axioms CST2.Filtration.fiber_eq
#print axioms CST2.Filtration.avg_const
#print axioms CST2.Filtration.avg_add
#print axioms CST2.Filtration.avg_mul
#print axioms CST2.Filtration.avg_mono
#print axioms CST2.Filtration.avg_nonneg
#print axioms CST2.Filtration.avg_ind_eq_one
#print axioms CST2.Filtration.markov
#print axioms CST2.Filtration.avg_univ
#print axioms CST2.Filtration.fiber_filter
#print axioms CST2.Filtration.avg_tower
