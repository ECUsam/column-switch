import ExposureDense
import ExposureSwiftMatrix

/-! Swift uses the same masked scalar tensor on the auxiliary uniform
row space. Active blocks use the identity, all other blocks are zero. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.SwiftRows
open Tensor ExposureSeed ExposureBad ExposureLabels ExposureScheme
open ExposureHistory ExposureSizes ExposureSwiftMatrix
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

abbrev Seeds (F : Type) [Field F] (m n : ℕ) := Fin m → Word Bool n → Fˣ

variable {F Ω : Type} [Field F] [DecidableEq F] {b n m k len : ℕ}
  (E : (Fin b → F) →ₗ[F] (Fin m → F)) (s : Ω → Seeds F m n)

def ideal (x : Message F b n) (i : Word Bool n) : F →ₗ[F] F :=
  if x i = 0 then 0 else LinearMap.id

theorem idealDim (x : Message F b n) :
    ∑ i, finrank F (LinearMap.range (ideal x i)) = (ExposureLabels.support x).card := by
  rw [ExposureLabels.support,card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : x i = 0
  · have he : ideal x i = 0 := by simp [ideal,hi]
    rw [he]
    simp [hi]
  · have he : ideal x i = LinearMap.id := by simp [ideal,hi]
    rw [he]
    have onto : LinearMap.range (LinearMap.id : F →ₗ[F] F) = ⊤ :=
      LinearMap.range_eq_top.mpr (fun y => ⟨y,rfl⟩)
    rw [onto,finrank_top,finrank_self]
    simp [hi]

def tooMany (Z : ℕ) (v : Rows F m n) :=
  Z < ExposureScalar.zeros (fun a : Fin m × Word Bool n => TensorImage.encode (v a.1) a.2)

theorem actual (Z : ℕ) (x : Message F b n) (w : Seeds F m n) :
    zeroTest Z x (rows E w) =
    tooMany Z (fun j i => (w j i : F) * E (x i) j) := by
  rw [zeroTest,ExposureSwiftMatrix.eval]
  rfl

theorem uniform (Z : ℕ) (x : Message F b n) (z : Rows F m n) :
    (Z < ExposureScalar.zeros (encoded (ideal x) z)) =
      tooMany Z (fun j i => if x i = 0 then 0 else z j i) := by
  have he (j : Fin m) (i : Word Bool n) :
      ideal x i (z j i) = if x i = 0 then 0 else z j i := by
    by_cases h : x i = 0 <;> simp [ideal,h]
  unfold ExposureScheme.encoded tooMany
  simp only [he]

def matrix (hk : k = b*2^n) (hl : len = m*2^n) (w : Ω) :=
  ExposureMatrix.A (rows E (s w)) hk hl

theorem cover [Fintype F] (odd : (2:F) ≠ 0) (hb : b ≤ m) (hr : ExposureTag.Full E b)
    (hk : k = b*2^n) (hl : len = m*2^n) (Z : ℕ) (hz : (b-1)*2^n ≤ Z)
    (w : Ω) (bad : ¬DenseRows.zeroCap (matrix E s hk hl w) Z) :
    ∃ M ∈ TensorCover.slots (ExposureTable.scalar (Fintype.card F) b m n Z 2 2),
      excess Z M (fun v => rows E (s v)) w := by
  by_contra h
  apply bad
  apply ExposureMatrix.zero
  intro x hx
  have pos := (scalar_pos x).mpr hx
  by_cases one : (ExposureLabels.support x).card = 1
  · exact single E (s w) x one hb hr hz odd
  have up := scalar_upper x
  rw [TensorMask.number] at up
  by_contra! he
  have lo : 2 ≤ (ExposureLabels.support x).card := by omega
  exact h ⟨_,mem_Icc.mpr ⟨lo,up⟩,⟨x,rfl⟩,hx,he⟩

end CST2.SwiftRows
#print axioms CST2.SwiftRows.idealDim
#print axioms CST2.SwiftRows.actual
#print axioms CST2.SwiftRows.uniform
#print axioms CST2.SwiftRows.cover
