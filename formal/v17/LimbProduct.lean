import LimbWords

/-! Mixed products on one finite word tape, including field elements with
multiple limbs and dyadic indices. Schedules compose by passing the next
request as a continuation, so they do not reserve fixed slots per limb. -/
open Finset
noncomputable section
namespace CST2.LimbProduct
open LimbSampling LimbWords

variable {W X Y Z : Type} [Fintype W]

/-- 'emit' appends an arbitrary continuation after the final accepted
answer. 'law' concerns the ideal evaluation, before imposing the cap. -/
structure Schedule (W X : Type) [Fintype W] [Fintype X] where
  emit : ∀ {Z : Type}, (X → Program W Z) → Program W Z
  law : ∀ {Z : Type} (f : Z → ℚ) (next : X → Program W Z),
    ideal f (emit next) = mean (fun x => ideal f (next x))

def one {m : ℕ} (r : Rule W m) : Schedule W (Fin m) where
  emit next := .ask r next
  law _ _ := rfl

variable [Fintype X] [Fintype Y]

def pair (p : Schedule W X) (q : Schedule W Y) : Schedule W (X × Y) where
  emit next := p.emit (fun x => q.emit (fun y => next (x,y)))
  law f next := by
    rw [p.law,mean_pair]
    exact congrArg mean (funext fun x => q.law f (fun y => next (x,y)))

def reindex (p : Schedule W X) (e : X ≃ Y) : Schedule W Y where
  emit next := p.emit (fun x => next (e x))
  law f next := by
    rw [p.law]
    exact mean_reindex e (fun y => ideal f (next y))

def empty (W X : Type) [Fintype W] [Fintype X] : Schedule W (Fin 0 → X) where
  emit next := next Fin.elim0
  law f next := by
    have h (u : Fin 0 → X) : u = Fin.elim0 := funext fun i => Fin.elim0 i
    refine Eq.trans (mean_const (X := Fin 0 → X) _).symm ?_
    exact congrArg mean (funext fun u => by rw [h u])

def batch (p : Schedule W X) : (n : ℕ) → Schedule W (Fin n → X)
  | 0 => empty W X
  | n+1 => reindex (pair p (batch p n)) (splitHead X n).symm

def program (p : Schedule W X) : Program W X := p.emit Program.done

theorem product_law (p : Schedule W X) (f : X → ℚ) :
    ideal f (program p) = mean f := p.law f Program.done

variable [Nonempty W]

theorem expectation (p : Schedule W X) (n : ℕ) (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) :
    mean (fun u => payoff f (run n (program p) u)) ≤ mean f :=
  (capped n _ f hf).trans_eq (product_law p f)

/-- The event on the left may use a smaller, path-dependent cutoff if it
still implies that the full capped run has completed with a bad value. -/
theorem transfer (p : Schedule W X) (n : ℕ) (B : (Fin n → W) → Prop) (A : X → Prop)
    (h : ∀ u, B u → ∃ x, run n (program p) u = some x ∧ A x) :
    ProductAverage.prob B ≤ ProductAverage.prob A :=
  (completed n _ B A h).trans_eq ((product_law p _).trans (mean_indicator A))

/-- 'e' can be any coordinate bijection, for example a chosen field basis.
The test may depend jointly on all indices and all field elements. -/
def mixed {m k b : ℕ} (r : Rule (Fin (2^b)) m) (h : k ≤ b)
    (e : (Fin 6 → Fin m) ≃ X) (s c : ℕ) :
    Schedule (Fin (2^b)) ((Fin s → Fin (2^k)) × (Fin c → X)) :=
  pair (batch (one (dyadic h)) s) (batch (reindex (batch (one r) 6) e) c)

theorem mixed_transfer {m k b : ℕ} (r : Rule (Fin (2^b)) m) (h : k ≤ b)
    (e : (Fin 6 → Fin m) ≃ X) (s c n : ℕ)
    (B : (Fin n → Fin (2^b)) → Prop) (A : ((Fin s → Fin (2^k)) × (Fin c → X)) → Prop)
    (complete : ∀ u, B u → ∃ x, run n (program (mixed r h e s c)) u = some x ∧ A x) :
    ProductAverage.prob B ≤ ProductAverage.prob A :=
  transfer (mixed r h e s c) n B A complete

end CST2.LimbProduct
#print axioms CST2.LimbProduct.product_law
#print axioms CST2.LimbProduct.expectation
#print axioms CST2.LimbProduct.transfer
#print axioms CST2.LimbProduct.mixed_transfer
