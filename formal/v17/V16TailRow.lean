import V16TailRate
import MotherRoot
import CodeRank
import OldSample
import Batch28

/-! A row draws its indices with replacement and its scalar coefficients
independently. The matrix is exposed here, so that a distance certificate
applies directly to the encoder used by the rank test. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Tail
open ProductAverage
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

abbrev Row (F : Type) (n d : ℕ) := (Fin d → Fin n) × (Fin d → F)

abbrev Tape (F : Type) (n d : ℕ) := Fin n → Row F n d

variable {F : Type} [Field F] {k d n : ℕ}

def matrix (k : ℕ) (a : Fin n → F) (w : Tape F n d) (i : Fin n) (j : Fin k) : F :=
  ∑ r, (w i).2 r * (a ((w i).1 r))^j.val

def mixed (a : Fin n → F) (x : Fin k → F) (r : Row F n d) : F :=
  ∑ i, MotherRoot.row (a (r.1 i)) x * r.2 i

theorem encode (a : Fin n → F) (x : Fin k → F) (w : Tape F n d) (i : Fin n) :
    CodeProject.encode (matrix k a w) x i = mixed a x (w i) := by
  simp only [CodeProject.encode,matrix,mixed,MotherRoot.row,smul_eq_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by rw [mul_assoc,mul_comm]

end CST2.V16Tail
