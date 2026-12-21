import FoldDraws
import FoldRecovery

/-! Specialize the finite conditional-draw rule to an actual folded
table. An invalid reply is rejected. For a legal reply the test is the
same discarded set as in FoldRecovery.recover. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.FoldRule
open FoldStage ReplyModel SingleReply

def charge (packed : Bool) (Q k R L i : ℕ) : ℚ :=
  ((Witness.threshold packed k i R (R + free (decide (i=1))) : ℚ) + 2 +
    L * (if i=1 then 4 else 2)) / Q

variable {E V U C : Type} [Field E] [Fintype E] [AddCommGroup V] [Module E V]
  [Fintype V] [AddCommGroup U] [Module E U] {n Z T L R m : ℕ}

def rule (packed : Bool) (k i : ℕ) (s : Table E V U C n Z T L R)
    (G : C → (Fin m → E) →ₗ[E] Pair E V) (q : C → (Fin R → E) → E[X]) (x : C) :
    FoldDraws.Rule (Fin R → E) E (charge packed (Fintype.card E) k R L i) where
  bad := seeds s (decide (i=1)) (Witness.threshold packed k i R) G x
  test z t :=
    let a := s.a₀ x + s.A x z
    let h := G x (Eliminate.H m z)
    let first := decide (i=1)
    legal first a (q x z) ∧ t ∈ Restore.accident s.D (s.F₀ x) (s.F₁ x) (s.present x) T
      (left first a h) (right first a h) (c₀ first h) (c₁ first h) (q x z)
  nonneg := by
    unfold charge
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (by decide +kernel))
      (mul_nonneg (Nat.cast_nonneg _) (by split <;> decide +kernel))
  limit := by
    intro z hz
    let first := decide (i=1)
    let a := s.a₀ x + s.A x z
    let h := G x (Eliminate.H m z)
    let bad := Restore.accident s.D (s.F₀ x) (s.F₁ x) (s.present x) T
      (left first a h) (right first a h) (c₀ first h) (c₁ first h) (q x z)
    change ProductAverage.prob (fun t => legal first a (q x z) ∧ t ∈ bad) ≤ _
    by_cases hq : legal first a (q x z)
    · have ht := fresh s first (Witness.threshold packed k i R) G x z hz (q x z) hq
      change (bad.card : ℚ) / Fintype.card E ≤ _ at ht
      simpa [ProductAverage.prob, hq, charge, first] using ht
    · simp only [ProductAverage.prob, hq, false_and, filter_false, card_empty,
        Nat.cast_zero, zero_div]
      unfold charge
      exact div_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (by decide +kernel))
        (mul_nonneg (Nat.cast_nonneg _) (by split <;> decide +kernel))) (Nat.cast_nonneg _)

/-- The seed event of a rule is independent of the adaptive polynomial. -/
theorem bad_eq (packed : Bool) (k i : ℕ) (s : Table E V U C n Z T L R)
    (G : C → (Fin m → E) →ₗ[E] Pair E V) (q : C → (Fin R → E) → E[X]) (x : C) :
    (rule packed k i s G q x).bad =
      seeds s (decide (i=1)) (Witness.threshold packed k i R) G x := rfl

end CST2.FoldRule
#print axioms CST2.FoldRule.bad_eq
