import LimbProduct

/-! Work cutoffs can vary from one execution to another. Agreement of a
completed short prefix with a longer tape is deterministic, so the cutoff
need not be independent of its tape. -/
noncomputable section
namespace CST2.LimbCutoff
open LimbSampling LimbProduct

variable {X W : Type} [Fintype W] {n k : ℕ}

theorem finished (x : X) (u : Fin n → W) : run n (.done x) u = some x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun j => u j.succ)

def take (h : k ≤ n) (u : Fin n → W) : Fin k → W := fun j => u (Fin.castLE h j)

theorem extend (h : k ≤ n) (u : Fin n → W) (p : Program W X) (x : X)
    (hx : run k p (take h u) = some x) : run n p u = some x := by
  induction k generalizing n p with
  | zero =>
    cases p with
    | done y =>
      rw [finished]
      exact hx
    | ask r next => contradiction
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ih (Nat.le_of_succ_le_succ h) (fun j => u j.succ) (advance p (u 0)) hx

def stopped (p : Program W X) (cut : (Fin n → W) → ℕ)
    (bound : ∀ u, cut u ≤ n) (u : Fin n → W) : Option X :=
  run (cut u) p (take (bound u) u)

theorem cost_le (p : Program W X) (cut : (Fin n → W) → ℕ)
    (bound : ∀ u, cut u ≤ n) (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) (u : Fin n → W) :
    payoff f (stopped p cut bound u) ≤ payoff f (run n p u) := by
  cases he : stopped p cut bound u with
  | none =>
    cases run n p u with
    | none => exact le_rfl
    | some y => exact hf y
  | some y => rw [extend (bound u) u p y he]

variable [Nonempty W]

theorem adaptive (p : Program W X) (cut : (Fin n → W) → ℕ)
    (bound : ∀ u, cut u ≤ n) (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) :
    mean (fun u => payoff f (stopped p cut bound u)) ≤ ideal f p :=
  (mean_mono (cost_le p cut bound f hf)).trans (capped n p f hf)

variable [Fintype X]

theorem product (p : Schedule W X) (cut : (Fin n → W) → ℕ)
    (bound : ∀ u, cut u ≤ n) (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) :
    mean (fun u => payoff f (stopped (program p) cut bound u)) ≤ mean f :=
  (adaptive (program p) cut bound f hf).trans_eq (product_law p f)

/-- Even the existence of a bad completed prefix (with its length
chosen in hindsight) is bounded by the full ideal product probability. -/
theorem any_prefix (p : Schedule W X) (B : (Fin n → W) → Prop) (A : X → Prop)
    (h : ∀ u, B u → ∃ k, ∃ hk : k ≤ n,
        ∃ x, run k (program p) (take hk u) = some x ∧ A x) :
    ProductAverage.prob B ≤ ProductAverage.prob A := by
  apply transfer p n
  intro u hu
  obtain ⟨_,hk,x,hx,hA⟩ := h u hu
  exact ⟨x,extend hk u _ x hx,hA⟩

end CST2.LimbCutoff
#print axioms CST2.LimbCutoff.finished
#print axioms CST2.LimbCutoff.extend
#print axioms CST2.LimbCutoff.cost_le
#print axioms CST2.LimbCutoff.adaptive
#print axioms CST2.LimbCutoff.product
#print axioms CST2.LimbCutoff.any_prefix
