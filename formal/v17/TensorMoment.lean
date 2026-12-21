import Filtration
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

/-! Appendix E.2, (14). Multiply the coefficient bounds conditionally
and extract a tail bound on the original sample space. The mass need
not be uniform. Local inequalities use no division by a cell mass. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TensorMoment
open Filtration
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800

def coeff (a i : ℕ) : ℚ := a.choose i

def rhs (β : ℚ) (d i : ℕ) : ℚ := coeff d i * β^i

theorem conv (a b u : ℕ) :
    coeff (a+b) u = ∑ ij ∈ antidiagonal u, coeff a ij.1 * coeff b ij.2 := by
  simp only [coeff,Nat.add_choose_eq,Nat.cast_sum,Nat.cast_mul]

theorem scale (β : ℚ) (a b u : ℕ) :
    rhs β (a+b) u = ∑ ij ∈ antidiagonal u, rhs β a ij.1 * rhs β b ij.2 := by
  simp only [rhs,conv,sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  have he : β^u = β^ij.1 * β^ij.2 := by rw [← pow_add,mem_antidiagonal.mp hij]
  rw [he]
  ring

variable {Ω : Type} [Fintype Ω]

def Known (R : Setoid Ω) (f : Ω → ℕ) : Prop :=
  ∀ x y, R.r x y → f y = f x

def Local (μ : Ω → ℚ) (β : ℚ) (R : Setoid Ω) (c : Ω → ℕ) (d : ℕ) : Prop :=
  ∀ x j, (∑ y ∈ fiber R x, μ y * coeff (c y) j) ≤
    (∑ y ∈ fiber R x, μ y) * rhs β d j

variable [Nonempty Ω]

theorem combine (R : Setoid Ω) (f g : Ω → ℚ)
    (h : ∀ x, ∑ y ∈ fiber R x, f y ≤ ∑ y ∈ fiber R x, g y) :
    ∑ y, f y ≤ ∑ y, g y := by
  let x := Classical.arbitrary Ω
  have ha : avg ⊤ (avg R f) x ≤ avg ⊤ (avg R g) x := by
    apply avg_mono
    intro y _
    exact div_le_div_of_nonneg_right (h y) (fiber_pos R y).le
  rw [avg_tower le_top,avg_tower le_top,avg_univ,avg_univ] at ha
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp ha

variable {μ : Ω → ℚ} {β : ℚ} {R : Setoid Ω} {old c : Ω → ℕ} {d : ℕ}

theorem cross (k : Known R old) (h : Local μ β R c d) (i j : ℕ) :
    (∑ y, μ y * (coeff (old y) i * coeff (c y) j)) ≤
      (∑ y, μ y * coeff (old y) i) * rhs β d j := by
  rw [sum_mul]
  apply combine R
  intro x
  have hp : 0 ≤ coeff (old x) i := Nat.cast_nonneg _
  calc
    _ = coeff (old x) i * (∑ y ∈ fiber R x, μ y * coeff (c y) j) := by
      rw [mul_sum]
      exact sum_congr rfl fun y hy => by rw [k x y (mem_fiber.mp hy)]; ring
    _ ≤ coeff (old x) i * ((∑ y ∈ fiber R x, μ y) * rhs β d j) :=
      mul_le_mul_of_nonneg_left (h x j) hp
    _ = _ := by
      rw [sum_mul,mul_sum]
      exact sum_congr rfl fun y hy => by rw [k x y (mem_fiber.mp hy)]; ring

theorem step (hb : 0 ≤ β) (k : Known R old) (h : Local μ β R c d)
    {m : ℕ} (ih : ∀ i, (∑ y, μ y * coeff (old y) i) ≤
      (∑ y, μ y) * rhs β m i) (u : ℕ) :
    (∑ y, μ y * coeff (old y + c y) u) ≤ (∑ y, μ y) * rhs β (m+d) u := by
  simp only [conv,scale,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro ij _
  have hp : 0 ≤ rhs β d ij.2 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb _)
  rw [← mul_assoc]
  exact (cross k h ij.1 ij.2).trans (mul_le_mul_of_nonneg_right (ih _) hp)

def total (charge : ℕ → Ω → ℕ) (n : ℕ) (x : Ω) : ℕ :=
  ∑ k ∈ range n, charge k x

variable {charge : ℕ → Ω → ℕ} {history : ℕ → Setoid Ω} {dim : ℕ → ℕ} {n : ℕ}

theorem aggregate (hb : 0 ≤ β)
    (prior : ∀ k < n, Known (history k) (total charge k))
    (cells : ∀ k < n, Local μ β (history k) (charge k) (dim k)) (u : ℕ) :
    (∑ y, μ y * coeff (total charge n y) u) ≤
      (∑ y, μ y) * rhs β (∑ k ∈ range n, dim k) u := by
  induction n generalizing u with
  | zero =>
    cases u with
    | zero => simp [total,coeff,rhs]
    | succ u => simp [total,coeff,rhs]
  | succ n ih =>
    have ph := prior n (Nat.lt_succ_self n)
    have ch := cells n (Nat.lt_succ_self n)
    have hh := step hb ph ch
      (ih (fun k hk => prior k (by omega)) (fun k hk => cells k (by omega))) u
    simpa only [total,sum_range_succ] using hh

omit [Nonempty Ω] in
theorem extract (hμ : ∀ x, 0 ≤ μ x) (f : Ω → ℕ) (u : ℕ) :
    (∑ y ∈ univ.filter (fun x => u ≤ f x), μ y) ≤ ∑ y, μ y * coeff (f y) u := by
  rw [sum_filter]
  apply sum_le_sum
  intro y _
  by_cases hy : u ≤ f y
  · rw [ite_eq_left hy]
    exact le_mul_of_one_le_right (hμ y) (Nat.one_le_cast.mpr (Nat.choose_pos hy))
  · rw [ite_eq_right hy]
    exact mul_nonneg (hμ y) (Nat.cast_nonneg _)

theorem tail (hμ : ∀ x, 0 ≤ μ x) (hb : 0 ≤ β)
    (prior : ∀ k < n, Known (history k) (total charge k))
    (cells : ∀ k < n, Local μ β (history k) (charge k) (dim k)) (u : ℕ) :
    (∑ y ∈ univ.filter (fun x => u ≤ total charge n x), μ y) ≤
      (∑ y, μ y) * rhs β (∑ k ∈ range n, dim k) u :=
  (extract hμ (total charge n) u).trans (aggregate hb prior cells u)

theorem paper (hμ : ∀ x, 0 ≤ μ x) (norm : ∑ x, μ x = 1)
    {γ q : ℚ} (hg : 0 ≤ γ) (hq : 0 < q)
    (prior : ∀ k < n, Known (history k) (total charge k))
    (cells : ∀ k < n, Local μ (γ/q) (history k) (charge k) (dim k))
    {m M : ℕ} (dims : ∑ k ∈ range n, dim k = m*M) (u : ℕ) :
    (∑ y ∈ univ.filter (fun x => u ≤ total charge n x), μ y) ≤
      ((m*M).choose u : ℚ) * (γ/q)^u := by
  have ht := tail hμ (div_nonneg hg hq.le) prior cells u
  rw [norm,one_mul,dims] at ht
  exact ht

end CST2.TensorMoment
#print axioms CST2.TensorMoment.conv
#print axioms CST2.TensorMoment.scale
#print axioms CST2.TensorMoment.combine
#print axioms CST2.TensorMoment.cross
#print axioms CST2.TensorMoment.step
#print axioms CST2.TensorMoment.aggregate
#print axioms CST2.TensorMoment.extract
#print axioms CST2.TensorMoment.tail
#print axioms CST2.TensorMoment.paper
