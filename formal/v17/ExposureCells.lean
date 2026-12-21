import TensorOrder
import TensorUniform
import TensorMask
import TensorMoment
import Mathlib.Logic.Equiv.Fin.Basic

/-! Rows are independent seed coordinates in the finite product.
Traverse them in row order. Within each row the mask gives the rank
of the next tensor address. The history records actual prior outputs,
not all seeds of the current row. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureHistory
open Tensor TensorMask TensorImage TensorMoment
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300

abbrev Rows (S : Type) (m n : ℕ) := Fin m → Word Bool n → S

variable {n : ℕ}

def slot (m : ℕ) (s : Word Bool n) : Fin (m*2^n) ≃ Fin m × Word Bool n :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.ofBijective _ (TensorOrder.permutation s)).symm)

def dimension {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (m : ℕ) (U : Word Bool n → Submodule F V) (s : Word Bool n) (k : ℕ) :=
  if h : k < m*2^n then finrank F (direction U (slot m s ⟨k,h⟩).2 s) else 0

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem dimension_eq (m : ℕ) (U : Word Bool n → Submodule F V) (s : Word Bool n)
    (i : Fin (m*2^n)) :
    dimension m U s i.val = finrank F (direction U (slot m s i).2 s) := by
  rw [dimension,dite_eq_left i.isLt]

theorem dims [FiniteDimensional F V] (m : ℕ) (U : Word Bool n → Submodule F V)
    (s : Word Bool n) :
    ∑ k ∈ range (m*2^n), dimension m U s k = m * ∑ j, finrank F (U j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have he := Fintype.sum_equiv (slot m s) (fun i => dimension m U s i.val)
    (fun p => finrank F (direction U p.2 s)) (dimension_eq m U s)
  rw [he,Fintype.sum_prod_type]
  simp only [sum_order,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

variable {Ω S : Type} [AddCommGroup S] [Module F S] {m : ℕ}
    (e : Ω ≃ Rows S m n) (L : Word Bool n → S →ₗ[F] V)
    (U : Word Bool n → Submodule F V) (c : Submodule F V → V → ℕ) (s : Word Bool n)

def out (i : Fin m) (a : Word Bool n) (x : Ω) : V :=
  encode (fun j => L j (e x i j)) a

def history (k : ℕ) : Setoid Ω where
  r x y := ∀ i : Fin (m*2^n), i.val < k →
    out e L (slot m s i).1 (slot m s i).2 x = out e L (slot m s i).1 (slot m s i).2 y
  iseqv := ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun h g i hi => (h i hi).trans (g i hi)⟩

def charge (k : ℕ) (x : Ω) :=
  if h : k < m*2^n then
    let p := slot m s ⟨k,h⟩
    c (direction U p.2 s) (out e L p.1 p.2 x)
  else 0

theorem charge_eq (i : Fin (m*2^n)) (x : Ω) :
    charge e L U c s i.val x =
      c (direction U (slot m s i).2 s) (out e L (slot m s i).1 (slot m s i).2 x) := by
  rw [charge,dite_eq_left i.isLt]

theorem prior (k : ℕ) (hk : k < m*2^n) :
    Known (history e L s k) (TensorMoment.total (charge e L U c s) k) := by
  intro x y h
  apply sum_congr rfl
  intro u hu
  have hu' := mem_range.mp hu
  let i : Fin (m*2^n) := ⟨u,hu'.trans hk⟩
  exact (charge_eq e L U c s i y).trans
    ((congrArg _ (h i hu').symm).trans (charge_eq e L U c s i x).symm)

end CST2.ExposureHistory
#print axioms CST2.ExposureHistory.dimension_eq
#print axioms CST2.ExposureHistory.dims
#print axioms CST2.ExposureHistory.charge_eq
#print axioms CST2.ExposureHistory.prior
