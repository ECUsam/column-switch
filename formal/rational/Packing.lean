import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Column Switch, Section 5.1

The first result applies to both native head claims (n = 31) and terminal
leaves (n = 7). The scalar component is supplied by the statement or by
evaluation of the terminal message. Only the differences are sent.

For quadratic packing we work in the challenge field. The two raw rows
are fixed by φ, and the quadratic generator z has orbit of length two.
The evaluation vector f is arbitrary. In particular φ need not be an
involution on the challenge field.
-/

namespace CST2.Packing

variable {E : Type*} [Field E] {n : ℕ}

def encode (w x : Fin (n+1) → E) : E × (Fin n → E) :=
  (∑ i, w i * x i, fun i => x i.succ - x 0)

def initial (w : Fin (n+1) → E) (p : E × (Fin n → E)) : E :=
  p.1 - ∑ i, w i.succ * p.2 i

def decode (w : Fin (n+1) → E) (p : E × (Fin n → E)) : Fin (n+1) → E :=
  Fin.cons (initial w p) (fun i => initial w p + p.2 i)

theorem recover_initial (w x : Fin (n+1) → E) (hw : ∑ i, w i = 1) :
    initial w (encode w x) = x 0 := by
  have h : (∑ i, w i * (x i - x 0)) = (∑ i, w i * x i) - x 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  rw [Fin.sum_univ_succ] at h
  simp only [sub_self, mul_zero, zero_add] at h
  unfold initial encode
  dsimp only
  rw [h]
  ring

theorem decode_encode (w x : Fin (n+1) → E) (hw : ∑ i, w i = 1) :
    decode w (encode w x) = x := by
  unfold decode
  rw [recover_initial w x hw]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [encode]

theorem encode_decode (w : Fin (n+1) → E) (p : E × (Fin n → E))
    (hw : ∑ i, w i = 1) : encode w (decode w p) = p := by
  apply Prod.ext
  · change (∑ i, w i * decode w p i) = p.1
    rw [Fin.sum_univ_succ]
    simp only [decode, Fin.cons_zero, Fin.cons_succ, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    rw [← add_assoc, ← add_mul, ← Fin.sum_univ_succ, hw, one_mul]
    exact sub_add_cancel _ _
  · funext i
    simp [encode, decode]

variable {I : Type*} [Fintype I]

def evalRow (X f : I → E) : E := ∑ i, X i * f i

/-- Apply the inverse automorphism to f before the second evaluation. -/
theorem unpack_eval (φ : E ≃+* E) (e : E) (X f : I → E) :
    e * evalRow X f + φ (e * evalRow X (φ.symm ∘ f)) =
      evalRow (fun i => e * X i + φ (e * X i)) f := by
  unfold evalRow
  simp only [Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.comp_apply, map_mul, RingEquiv.apply_symm_apply]
  ring

/-- The three vectors use these two evaluations and a separate anchor Xh.
The anchor is irrelevant to the algebra of unpacking the raw pair. -/
theorem unpack_rows (φ : E ≃+* E) (z : E) (hz : φ z ≠ z) (hz₂ : φ (φ z) = z)
    (a b f : I → E) (ha : ∀ i, φ (a i) = a i) (hb : ∀ i, φ (b i) = b i) :
    let X := fun i => a i + z * b i
    let A₀ := evalRow X f
    let A₁ := evalRow X (φ.symm ∘ f)
    let e₀ := φ z / (φ z - z)
    let e₁ := 1 / (z - φ z)
    e₀ * A₀ + φ (e₀ * A₁) = evalRow a f ∧
    e₁ * A₀ + φ (e₁ * A₁) = evalRow b f := by
  dsimp only
  rw [unpack_eval, unpack_eval]
  have h₀ := sub_ne_zero.mpr hz
  have h₁ := sub_ne_zero.mpr (Ne.symm hz)
  constructor <;> refine congrArg (fun X => evalRow X f) ?_ <;> funext i <;>
    simp only [map_add, map_mul, map_div₀, map_sub, map_one, hz₂, ha, hb] <;>
    field_simp <;> ring

end CST2.Packing

#print axioms CST2.Packing.recover_initial
#print axioms CST2.Packing.decode_encode
#print axioms CST2.Packing.encode_decode
#print axioms CST2.Packing.unpack_eval
#print axioms CST2.Packing.unpack_rows
