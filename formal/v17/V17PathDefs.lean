import ProductAverage
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! An adaptive nonnegative process. Ties between equal empirical
masses are broken by the index so that one labelled subset determines
at most one trajectory of row addresses. -/
open scoped Classical
noncomputable section
namespace CST2.V17Path

abbrev Step (n m : ℕ) := Fin n × Fin m

variable {n m : ℕ} {S B Y : Type}

def before (u v : Step n m) : Prop :=
  v.2 ≤ u.2 ∧ (u.2 = v.2 → u.1 < v.1)

variable (next : S → Fin n → Fin m → B → Y → S)
    (Z : S → Fin n → Fin m → B → Y → ℝ)

def product (w : Fin n → B) (y : Fin n → Y) : S → List (Step n m) → ℝ
  | _, [] => 1
  | s, a :: l =>
    Z s a.1 a.2 (w a.1) (y a.1) *
      product w y (next s a.1 a.2 (w a.1) (y a.1)) l

def Good (s : S) (c : ℝ) (w : Fin n → B) : Prop :=
  ∀ l : List (Step n m), (l.map Prod.fst).Nodup → l.Pairwise before →
    ∀ y : Fin n → Y, product next Z w y s l ≤
      (c*m)^l.length * n.choose l.length * n * 2^160

theorem product_cons (w : Fin n → B) (y : Fin n → Y) (s : S)
    (a : Step n m) (l : List (Step n m)) :
    product next Z w y s (a::l) = Z s a.1 a.2 (w a.1) (y a.1) *
      product next Z w y (next s a.1 a.2 (w a.1) (y a.1)) l := rfl

end CST2.V17Path
