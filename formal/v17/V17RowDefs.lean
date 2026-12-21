import V17RowPivot
import V17Core

/-! Concrete capped message sets and the tax on the largest projection fiber. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
open V16Lists V17Core Real

variable {F : Type} [Field F] [Fintype F]

def admissible (a : Sheet) (R : Finset (Fin a.k → F)) : Prop :=
  R.card = a.p.m ∧ TailGroup.sparse (TailLine.collinear F) a.p.b R

def response (a : Sheet) (x : Fin a.n → F) (r : Row F a.n a.d) (y : F) (u : Fin a.k → F) :=
  mixed x u r = y

def fee (a : Sheet) (x : Fin a.n → F) (r : Row F a.n a.d) (R : Finset (Fin a.k → F)) :=
  (beta a:ℝ) * ((R.sup fun u => (R.filter fun z => view x z r.1 = view x u r.1).card:ℕ):ℝ) / R.card

omit [Fintype F] in
theorem fee_nn (a : Sheet) (ok : Ready a) (x : Fin a.n → F) (r : Row F a.n a.d)
    (R : Finset (Fin a.k → F)) : 0 ≤ fee a x r R := by
  have : (0:ℝ) ≤ beta a := by exact_mod_cast ok.weight
  unfold fee
  positivity

end CST2.V17Row
