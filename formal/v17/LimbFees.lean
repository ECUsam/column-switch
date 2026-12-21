import LimbRate
import FreshLedger

/-! Transfer an ideal charge to the alphabet of one raw tape coordinate.
The local cover must exhibit a completed, charged response on that same
coordinate. Rejections and unused words cost no extra probability term. -/
noncomputable section
namespace CST2.LimbFees
open LimbSampling LimbProduct TapeFees ProductAverage

variable {R W X : Type} [Fintype W] [Nonempty W] [Fintype X] {n : ℕ}

def hit (p : Schedule W X) (f : Fee X) (u : Fin n → W) : Prop :=
  ∃ k, ∃ hk : k ≤ n, ∃ x, run k (program p) (LimbCutoff.take hk u) = some x ∧ f.test x

variable [Fintype R]

theorem raw_bound (e : R ≃ (Fin n → W)) (p : Schedule W X) (f : Fee X) (B : R → Prop)
    (h : ∀ z, B z → hit p f (e z)) : prob B ≤ f.amount :=
  (LimbRate.event e p B f.test h).trans f.bound

/-- Choose the identity for words and 'LimbRate.bearBlocks' or
'LimbRate.goldBlocks' for a finite sequence of rate blocks. -/
def raw (e : R ≃ (Fin n → W)) (p : Schedule W X) (f : Fee X) (B : R → Prop)
    (h : ∀ z, B z → hit p f (e z)) : Fee R :=
  ⟨B,f.amount,raw_bound e p f B h⟩

def prefixFee (e : R ≃ (Fin n → W)) (p : Schedule W X) (f : Fee X) : Fee R :=
  raw e p f (fun z => hit p f (e z)) (fun _ h => h)

theorem same_amount (e : R ≃ (Fin n → W)) (p : Schedule W X) (f : Fee X) :
    (prefixFee e p f).amount = f.amount := rfl

theorem covers (e : R ≃ (Fin n → W)) (p : Schedule W X) (f : Fee X)
    {k : ℕ} (hk : k ≤ n) (z : R) (x : X)
    (done : run k (program p) (LimbCutoff.take hk (e z)) = some x) (bad : f.test x) :
    (prefixFee e p f).test z :=
  ⟨k,hk,x,done,bad⟩

variable {J : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
  {q : ℚ}

/-- This is precisely the payment required by ordinary and post-gate
first reads. Fix all coordinates other than k before choosing the fee. -/
theorem paid (B : (∀ j, Y j) → Prop) (k : J) (w : ∀ j, Y j)
    (e : Y k ≃ (Fin n → W)) (p : Schedule W X) (f : Fee X)
    (hf : f.amount ≤ q) (h : ∀ z, B (Function.update w k z) → hit p f (e z)) :
    FreshLedger.paid B q k w :=
  ⟨prefixFee e p f,hf,h⟩

/-- A residual coordinate may select the local schedule and test
provided that each residual choice respects the same charge. -/
theorem split_paid {U : Type} [Fintype U] [Nonempty U]
    (B : (∀ j, Y j) → Prop) (k : J) (w : ∀ j, Y j)
    (e : Y k ≃ U × (Fin n → W)) (p : U → Schedule W X) (f : U → Fee X)
    (hf : ∀ u, (f u).amount ≤ q)
    (h : ∀ u v, B (Function.update w k (e.symm (u,v))) → hit (p u) (f u) v) :
    FreshLedger.paid B q k w := by
  let A := fun z => B (Function.update w k z)
  have hb : prob A ≤ q := by
    apply ProductAverage.pointwise e
    intro u
    exact (raw_bound (Equiv.refl _) (p u) (f u) _ (h u)).trans (hf u)
  exact ⟨⟨A,q,hb⟩,le_rfl,fun _ hz => hz⟩

end CST2.LimbFees
#print axioms CST2.LimbFees.raw_bound
#print axioms CST2.LimbFees.same_amount
#print axioms CST2.LimbFees.covers
#print axioms CST2.LimbFees.paid
#print axioms CST2.LimbFees.split_paid
