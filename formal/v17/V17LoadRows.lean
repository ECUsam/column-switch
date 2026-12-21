import V16Lists

/-! A projected collision need not use the same pair at every row. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Load

variable {I M H : Type} (A : I → M → H) (R : Finset M)

def collision (i : I) := ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ A i x = A i y

def rows [Fintype I] : Finset I := univ.filter (collision A R)

theorem mem_rows [Fintype I] (i : I) : i ∈ rows A R ↔ collision A R i := by simp [rows]

end CST2.V17Load
