import LimbCutoff

/-! Each fresh rate block is split into little-endian words. Uniformity
is transported by explicit bijections. Consecutive blocks remain in order.
No padding or byte consumption is inserted at a rejection. -/
noncomputable section
namespace CST2.LimbRate
open LimbSampling LimbProduct LimbCutoff
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800

def digits (m : ℕ) : (n : ℕ) → Fin (m^n) ≃ (Fin n → Fin m)
  | 0 => {
      toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨0,by simp⟩
      left_inv := fun i => by
        apply Fin.ext
        have hi := i.isLt
        simp only [pow_zero] at hi
        exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)).symm
      right_inv := fun _ => funext fun j => Fin.elim0 j }
  | n+1 =>
    (finCongr (pow_succ m n)).trans
      (finProdFinEquiv.symm.trans
        ((Equiv.prodComm _ _).trans
          ((Equiv.prodCongr (Equiv.refl _) (digits m n)).trans
            (splitHead (Fin m) n).symm)))

theorem low (m n : ℕ) (x : Fin (m^(n+1))) : (digits m (n+1) x 0).val = x.val % m := rfl

theorem higher (m n : ℕ) (x : Fin (m^(n+1))) (j : Fin n) :
    digits m (n+1) x j.succ =
      digits m n ((finCongr (pow_succ m n) x).divNat) j := rfl

variable {a b c : ℕ} {R W X : Type}

def flatten (a : ℕ) (e : R ≃ (Fin c → W)) :
    (Fin a → R) ≃ (Fin (a*c) → W) where
  toFun u j := e (u (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  invFun v i := e.symm fun j => v (finProdFinEquiv (i,j))
  left_inv u := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv v := by
    funext j
    simp only [Equiv.apply_symm_apply,Prod.mk.eta]

theorem in_order (e : R ≃ (Fin c → W)) (u : Fin a → R) (i : Fin a) (j : Fin c) :
    flatten a e u (finProdFinEquiv (i,j)) = e (u i) j := by
  change e (u (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

def blocks (a : ℕ) (h : b*c = 1344) :
    (Fin a → Fin (2^1344)) ≃ (Fin (a*c) → Fin (2^b)) :=
  flatten a ((finCongr (show 2^1344 = (2^b)^c by rw [← pow_mul,h])).trans (digits (2^b) c))

def bearBlocks (a : ℕ) := blocks a (show 32*42 = 1344 by decide)
def goldBlocks (a : ℕ) := blocks a (show 64*21 = 1344 by decide)

variable [Fintype R] [Fintype W] [Nonempty W] [Fintype X]

theorem expectation (e : R ≃ (Fin a → W)) (p : Schedule W X)
    (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) :
    mean (fun z => payoff f (run a (program p) (e z))) ≤ mean f :=
  (mean_reindex e (fun u => payoff f (run a (program p) u))).trans_le
    (LimbProduct.expectation p a f hf)

theorem event (e : R ≃ (Fin a → W)) (p : Schedule W X) (B : R → Prop) (A : X → Prop)
    (h : ∀ z, B z → ∃ k, ∃ hk : k ≤ a,
        ∃ x, run k (program p) (LimbCutoff.take hk (e z)) = some x ∧ A x) :
    ProductAverage.prob B ≤ ProductAverage.prob A := by
  have he : ProductAverage.prob B = ProductAverage.prob (fun u => B (e.symm u)) := by
    rw [← mean_indicator,← mean_indicator]
    exact (mean_reindex e.symm (Filtration.ind B)).symm
  rw [he]
  apply any_prefix p
  intro u hu
  simpa only [Equiv.apply_symm_apply] using h _ hu

end CST2.LimbRate
#print axioms CST2.LimbRate.low
#print axioms CST2.LimbRate.higher
#print axioms CST2.LimbRate.in_order
#print axioms CST2.LimbRate.expectation
#print axioms CST2.LimbRate.event
