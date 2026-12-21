import ExposureMap
import ExposureSupport
import ExposureOne

/-! Appendix E.2. A diagonal rescaling of a fixed full-rank seed is
realized by taking its rescaled basis images as a dense coefficient
array. A message supported on one block has exactly one whole tensor
row of zero symbols for each zero of the underlying seed codeword. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureSwiftMatrix
open Tensor ExposureSeed ExposureLabels
set_option maxHeartbeats 2700000
set_option maxRecDepth 6400

variable {F : Type} [Field F] {b m n Z : ℕ}
    (E : (Fin b → F) →ₗ[F] (Fin m → F)) (w : Fin m → Word Bool n → Fˣ)

def rows : Seed F b m n := fun j i h => (w j i : F) * E (Pi.single h 1) j

theorem coord (x : Fin b → F) (j : Fin m) (i : Word Bool n) :
    dot x (rows E w j i) = (w j i : F) * E x j := by
  change (∑ h, ((w j i : F) * E (Pi.single h 1) j) * x h) = _
  simp only [mul_assoc,← mul_sum]
  exact congrArg (fun y => (w j i : F) * y) (BlockColumns.eval E (Equiv.refl _) x j)

theorem eval (x : Message F b n) :
    encode x (rows E w) =
      fun a => TensorImage.encode (fun i => (w a.1 i : F) * E (x i) a.1) a.2 := by
  funext a
  simp only [encode,coord]

variable [DecidableEq F]

theorem count (x : Message F b n) (i : Word Bool n) (hi : support x = {i})
    (odd : (2:F) ≠ 0) :
    ExposureScalar.zeros (encode x (rows E w)) =
      (ExposureTag.blanks (E (x i))).card * 2^n := by
  have only (k : Word Bool n) (hk : k ≠ i) : x k = 0 := by
    by_contra ne
    have hm := ExposureSupport.mem_support.mpr ne
    rw [hi,mem_singleton] at hm
    exact hk hm
  have he (j : Fin m) (a : Word Bool n) :
      encode x (rows E w) (j,a) = 0 ↔ E (x i) j = 0 := by
    rw [eval]
    have hs := ExposureOne.sparse odd (fun k => (w j k : F) * E (x k) j) i
      (by intro k hk; simp [only k hk]) a
    simpa only [mul_eq_zero,Units.ne_zero,false_or] using hs
  rw [ExposureScalar.zeros,Fintype.sum_prod_type]
  simp only [he,sum_const,card_univ,word_card,Fintype.card_bool,smul_eq_mul,← mul_sum]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm]
  have eq : univ.filter (fun j => E (x i) j = 0) = ExposureTag.blanks (E (x i)) := by
    ext j
    simp only [ExposureTag.blanks,mem_filter]
  rw [eq]

theorem single (x : Message F b n) (h : (support x).card = 1) (_hb : b ≤ m)
    (hr : ExposureTag.Full E b) (hz : (b-1)*2^n ≤ Z) (odd : (2:F) ≠ 0) :
    ExposureScalar.zeros (encode x (rows E w)) ≤ Z := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h
  have hx : x i ≠ 0 := ExposureSupport.mem_support.mp (by rw [hi]; exact mem_singleton_self i)
  have lt := ExposureTag.few E hr ⟨x i,hx⟩ (fun _ => 1)
  have unscaled : ExposureTag.output E ⟨x i,hx⟩ (fun _ => 1) = E (x i) := by
    funext j
    simp [ExposureTag.output]
  rw [unscaled] at lt
  rw [count E w x i hi odd]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt lt)) hz

end CST2.ExposureSwiftMatrix
#print axioms CST2.ExposureSwiftMatrix.coord
#print axioms CST2.ExposureSwiftMatrix.eval
#print axioms CST2.ExposureSwiftMatrix.count
#print axioms CST2.ExposureSwiftMatrix.single
