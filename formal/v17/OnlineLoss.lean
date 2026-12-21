import WorkBudget
import ProductAverage

/-! Appendix B.4. A finite tree of adaptive queries. The next node and
the decision to stop may depend arbitrarily on all preceding answers.
Only fresh permutation entries increase the counter p. Equal-law nodes
allow other randomness and repeated or deterministic queries. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.OnlineLoss
open WorkBudget ProductAverage
set_option maxHeartbeats 1400000

structure Law (A : Type) [Fintype A] where
  mass : A → ℚ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

/-- One local comparison, uniform over all bounded continuations. -/
structure Step (A : Type) [Fintype A] (t p : ℕ) where
  actual : Law A
  model : Law A
  dominates : ∀ f : A → ℚ, (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
    (∑ a, actual.mass a * f a) ≤
      (∑ a, model.mass a * f a) + (sponge t (p+1) - sponge t p)

inductive Exec (W : Type) (t : ℕ) : ℕ → Type 1 where
  | stop {p : ℕ} (w : W) : Exec W t p
  | same {p : ℕ} {A : Type} [Fintype A] (k : Law A)
      (next : A → Exec W t p) : Exec W t p
  | fresh {p : ℕ} {A : Type} [Fintype A] (hp : p < t) (k : Step A t p)
      (next : A → Exec W t (p+1)) : Exec W t p

variable {Ω W A : Type} {t p : ℕ}

def certain (a : A) [Fintype A] : Law A where
  mass b := if a=b then 1 else 0
  nonneg b := by split <;> simp
  total := by simp

def weighted [Fintype A] (k : Law A) (f : A → ℚ) : ℚ := ∑ a, k.mass a * f a

def expect : {p : ℕ} → Exec W t p → Bool → (W → ℕ → ℚ) → ℚ
  | p, .stop w, _, f => f w p
  | _, @Exec.same _ _ _ A inst k next, real, f => @weighted A inst k (fun a => expect (next a) real f)
  | _, @Exec.fresh _ _ _ A inst _ k next, real, f =>
    @weighted A inst (if real then k.actual else k.model) (fun a => expect (next a) real f)

def realProb (d : Exec W t 0) (bad : W → Prop) : ℚ :=
  expect d true (fun w _ => if bad w then 1 else 0)

def Matches [Fintype Ω] (d : Exec W t 0) (out : Ω → W) (P : Ω → ℕ) : Prop :=
  ∀ f : W → ℕ → ℚ, expect d false f = (∑ w, f (out w) (P w)) / Fintype.card Ω

theorem average_bounds [Fintype A] (k : Law A) (f : A → ℚ)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ (∑ a, k.mass a * f a) ∧ (∑ a, k.mass a * f a) ≤ 1 := by
  refine ⟨sum_nonneg (fun a _ => mul_nonneg (k.nonneg a) (h a).1), ?_⟩
  exact (sum_le_sum (fun a _ => mul_le_of_le_one_right (k.nonneg a) (h a).2)).trans_eq k.total

theorem bounded (d : Exec W t p) (f : W → ℕ → ℚ)
    (hf : ∀ w n, 0 ≤ f w n ∧ f w n ≤ 1) :
    0 ≤ expect d true f ∧ expect d true f ≤ 1 := by
  induction d with
  | stop w => exact hf w _
  | same k next ih => exact average_bounds k _ ih
  | fresh _ k next ih => exact average_bounds k.actual _ ih

theorem shift [Fintype A] (k : Law A) (f g : A → ℚ) (c : ℚ)
    (h : ∀ a, f a + c ≤ g a) :
    (∑ a, k.mass a * f a) + c ≤ ∑ a, k.mass a * g a := by
  calc
    _ = ∑ a, k.mass a * (f a + c) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, k.total, one_mul]
    _ ≤ _ := sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (k.nonneg a))

/-- Charge the next increment *under the model law* at every fresh
node. The actual continuation stays in [0,1] since no charge is included
in the continuation tested by the local domination inequality. -/
theorem stopped (d : Exec W t p) (f : W → ℕ → ℚ)
    (hf : ∀ w n, 0 ≤ f w n ∧ f w n ≤ 1) :
    expect d true f + sponge t p ≤ expect d false (fun w n => f w n + sponge t n) := by
  induction d with
  | stop w => exact le_rfl
  | same k next ih => exact shift k _ _ _ ih
  | @fresh p A inst hp k next ih =>
    let u := fun a => expect (next a) true f
    have hu := k.dominates u (fun a => (bounded (next a) f hf).1)
      (fun a => (bounded (next a) f hf).2)
    have hu' := add_le_add_left hu (sponge t p)
    simp only [add_assoc, sub_add_cancel] at hu'
    exact hu'.trans (shift k.model _ _ _ ih)

/-- At the root, the initial counter is zero. Only the *simulated*
stopping count P appears in the final expectation. -/
theorem transfer [Fintype Ω] (d : Exec W t 0) (out : Ω → W) (P : Ω → ℕ)
    (bad : W → Prop) (hm : Matches d out P) :
    realProb d bad ≤ prob (fun w => bad (out w)) +
      (∑ w, sponge t (P w)) / Fintype.card Ω := by
  have h := stopped d (fun w _ => if bad w then 1 else 0)
    (fun w _ => by split <;> simp)
  rw [hm, show sponge t 0 = 0 by simp [sponge], add_zero, sum_add_distrib, add_div] at h
  unfold realProb prob
  rw [card_filter, Nat.cast_sum]
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h

end CST2.OnlineLoss
#print axioms CST2.OnlineLoss.average_bounds
#print axioms CST2.OnlineLoss.bounded
#print axioms CST2.OnlineLoss.shift
#print axioms CST2.OnlineLoss.stopped
#print axioms CST2.OnlineLoss.transfer
