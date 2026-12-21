import ProductAverage
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Appendix B. Independent finite word streams. A rejected word advances
the cursor but leaves the sampler in the same state. At the cutoff an
unfinished state emits no value. There is no renormalization by success. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.LimbSampling

set_option maxHeartbeats 1600000
variable {W X Y : Type}

def mean [Fintype X] (f : X → ℚ) : ℚ := (∑ x, f x) / Fintype.card X

theorem mean_const [Fintype X] [Nonempty X] (c : ℚ) : mean (fun _ : X => c) = c := by
  have hx : (Fintype.card X : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hx]

theorem mean_mono [Fintype X] {f g : X → ℚ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem mean_reindex [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℚ) :
    mean (fun x => f (e x)) = mean f := by
  rw [mean,mean,Fintype.card_congr e,Fintype.sum_equiv e _ f (fun _ => rfl)]

theorem mean_pair [Fintype X] [Fintype Y] (f : X × Y → ℚ) :
    mean f = mean (fun x => mean fun y => f (x,y)) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_assoc]

theorem mean_indicator [Fintype X] (A : X → Prop) :
    mean (Filtration.ind A) = ProductAverage.prob A := by
  have he : ∑ x, Filtration.ind A x = ((univ.filter A).card : ℚ) := by
    calc
      _ = ∑ _x ∈ univ.filter A, (1:ℚ) := by
        rw [sum_filter]
        rfl
      _ = _ := by simp
  rw [mean,he,ProductAverage.prob]

def splitHead (W : Type) (n : ℕ) : (Fin (n+1) → W) ≃ W × (Fin n → W) where
  toFun u := (u 0,fun j => u j.succ)
  invFun z := Fin.cases z.1 z.2
  left_inv u := by
    funext j
    cases j using Fin.cases <;> rfl
  right_inv _ := rfl

variable [Fintype W]

/-- The one-word identity credits a rejection with exactly the reference
mean. It is checked separately for each concrete decoding rule. -/
structure Rule (W : Type) [Fintype W] (m : ℕ) where
  read : W → Option (Fin m)
  pos : 0 < m
  fair : ∀ f : Fin m → ℚ,
    mean (fun w => ((read w).map f).getD (mean f)) = mean f

inductive Program (W : Type) [Fintype W] (X : Type) where
  | done : X → Program W X
  | ask {m : ℕ} : Rule W m → (Fin m → Program W X) → Program W X

def ideal (f : X → ℚ) : Program W X → ℚ
  | .done x => f x
  | .ask _ next => mean fun j => ideal f (next j)

def advance : Program W X → W → Program W X
  | .done x, _ => .done x
  | .ask r next, w => ((r.read w).map next).getD (.ask r next)

def stop : Program W X → Option X
  | .done x => some x
  | .ask _ _ => none

def run : (n : ℕ) → Program W X → (Fin n → W) → Option X
  | 0, p, _ => stop p
  | n+1, p, u => run n (advance p (u 0)) (fun j => u j.succ)

def payoff (f : X → ℚ) (a : Option X) : ℚ := (a.map f).getD 0

theorem ideal_nonneg {f : X → ℚ} (hf : ∀ x, 0 ≤ f x) (p : Program W X) :
    0 ≤ ideal f p := by
  induction p with
  | done x => exact hf x
  | ask r next ih =>
    rw [ideal,mean]
    exact div_nonneg (sum_nonneg fun j _ => ih j) (Nat.cast_nonneg _)

variable [Nonempty W]

theorem one_word (f : X → ℚ) (p : Program W X) :
    mean (fun w => ideal f (advance p w)) = ideal f p := by
  cases p with
  | done x => exact mean_const (f x)
  | ask r next =>
    refine Eq.trans ?_ (r.fair fun j => ideal f (next j))
    apply congrArg mean
    funext w
    rw [advance]
    cases r.read w <;> rfl

/-- Capped expectation for any nonnegative continuation, including arbitrary
adaptive choices of the next request from the previous accepted answers. -/
theorem capped (n : ℕ) (p : Program W X) (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) :
    mean (fun u => payoff f (run n p u)) ≤ ideal f p := by
  induction n generalizing p with
  | zero =>
    rw [show (fun u => payoff f (run 0 p u)) =
          (fun _ : Fin 0 → W => payoff f (stop p)) from rfl,mean_const]
    cases p with
    | done x => exact le_rfl
    | ask r next => exact ideal_nonneg hf (.ask r next)
  | succ n ih =>
    let g : W × (Fin n → W) → ℚ := fun z => payoff f (run n (advance p z.1) z.2)
    change mean (fun u => g (splitHead W n u)) ≤ _
    rw [mean_reindex,mean_pair,← one_word f p]
    exact mean_mono fun w => ih (advance p w)

/-- Inclusion is sufficient. The charged event may depend on rejected
words, total work, and the unread suffix. It must imply completion. -/
theorem completed (n : ℕ) (p : Program W X) (B : (Fin n → W) → Prop) (A : X → Prop)
    (h : ∀ u, B u → ∃ x, run n p u = some x ∧ A x) :
    ProductAverage.prob B ≤ ideal (Filtration.ind A) p := by
  rw [← mean_indicator]
  have ha (x : X) : 0 ≤ Filtration.ind A x := by
    unfold Filtration.ind
    split <;> decide
  refine le_trans (mean_mono ?_) (capped n p _ ha)
  intro u
  by_cases hu : B u
  · obtain ⟨x,hx,hA⟩ := h u hu
    simp [hx,payoff,Filtration.ind,hA,hu]
  · simp only [Filtration.ind,ite_eq_right hu]
    cases run n p u with
    | none => exact le_rfl
    | some x => exact ha x

end CST2.LimbSampling
#print axioms CST2.LimbSampling.mean_const
#print axioms CST2.LimbSampling.mean_mono
#print axioms CST2.LimbSampling.mean_reindex
#print axioms CST2.LimbSampling.mean_pair
#print axioms CST2.LimbSampling.mean_indicator
#print axioms CST2.LimbSampling.ideal_nonneg
#print axioms CST2.LimbSampling.one_word
#print axioms CST2.LimbSampling.capped
#print axioms CST2.LimbSampling.completed
