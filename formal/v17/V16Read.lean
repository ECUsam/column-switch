import FreshLedger

/-! Pull a single-coordinate test back to the actual stream alphabet.
A product equivalence makes the selected draw uniform after discarding
the unused suffix. The failure event can depend on all other coordinates. -/
open Function
open scoped Classical
noncomputable section
namespace CST2.V16Read
open TapeFees ProductAverage FreshLedger

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [Nonempty B]

theorem uniform (e : X ≃ A × B) (P : A → Prop) :
    prob (fun x => P (e x).1) = prob P :=
  (TapeFees.rename e (fun y => P y.1)).trans (DrawLaw.marginal P)

def product (e : X ≃ A × B) (f : Fee A) : Fee X where
  test x := f.test (e x).1
  amount := f.amount
  bound := (uniform e f.test).trans_le f.bound

def single (e : X ≃ A) (f : Fee A) : Fee X where
  test x := f.test (e x)
  amount := f.amount
  bound := (TapeFees.rename e f.test).trans_le f.bound

def empty (X : Type) [Fintype X] : Fee X where
  test _ := False
  amount := 0
  bound := by simp [prob]

theorem product_amount (e : X ≃ A × B) (f : Fee A) :
    (product e f).amount = f.amount := rfl

theorem single_amount (e : X ≃ A) (f : Fee A) :
    (single e f).amount = f.amount := rfl

theorem empty_amount (X : Type) [Fintype X] : (empty X).amount = 0 := rfl

variable {J : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
    {bad : (∀ j, Y j) → Prop} {q : ℚ} {k : J} {w : ∀ j, Y j}

theorem paid_product (e : Y k ≃ A × B) (f : Fee A) (hq : f.amount ≤ q)
    (cover : ∀ b, bad (update w k b) → f.test (e b).1) : paid bad q k w :=
  ⟨product e f,hq,cover⟩

theorem paid_single (e : Y k ≃ A) (f : Fee A) (hq : f.amount ≤ q)
    (cover : ∀ b, bad (update w k b) → f.test (e b)) : paid bad q k w :=
  ⟨single e f,hq,cover⟩

theorem paid_empty (hq : 0 ≤ q) (none : ∀ b, ¬ bad (update w k b)) :
    paid bad q k w :=
  ⟨empty (Y k),hq,none⟩

end CST2.V16Read
