import TensorMask
import TensorOrders
import Mathlib.Algebra.BigOperators.Fin

/-! E.1 to E.2. Concatenating the rows uses the same mask on every
row. A bijection identifies the steps with the physical outputs. The
local estimates and their adaptation to the filtration remain explicit. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.TensorTotal
open Tensor TensorMask TensorMoment
set_option maxHeartbeats 2800000

variable {F V J : Type} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype J] {n l : ℕ}
  (U : Word Bool n → Submodule F V)

theorem dims (s : Word Bool n) (e : Fin l ≃ J × Word Bool n) (dim : ℕ → ℕ)
    (h : ∀ i : Fin l, dim i.val = finrank F (direction U (e i).2 s)) :
    ∑ k ∈ range l, dim k = Fintype.card J * ∑ i, finrank F (U i) := by
  calc
    _ = ∑ i : Fin l, dim i.val := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ a : J × Word Bool n, finrank F (direction U a.2 s) :=
      Fintype.sum_equiv e _ _ h
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_order,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {μ : Ω → ℚ}
    {charge : Word Bool n → ℕ → Ω → ℕ} {history : Word Bool n → ℕ → Setoid Ω}
    {dim : Word Bool n → ℕ → ℕ}

theorem bound (hμ : ∀ x, 0 ≤ μ x) (norm : ∑ x, μ x = 1)
    {γ q : ℚ} (hg : 0 ≤ γ) (hq : 0 < q)
    (prior : ∀ s k, k < l → Known (history s k) (TensorMoment.total (charge s) k))
    (cells : ∀ s k, k < l → Local μ (γ/q) (history s k) (charge s k) (dim s k))
    (e : Word Bool n → Fin l ≃ J × Word Bool n)
    (h : ∀ s, ∀ i : Fin l, dim s i.val = finrank F (direction U (e s i).2 s))
    (u : ℕ) (bad : Ω → Prop)
    (found : ∀ x, bad x → ∃ s, u ≤ TensorMoment.total (charge s) l x) :
    (∑ x ∈ univ.filter bad, μ x) ≤
      ((2^n : ℕ) : ℚ) * ((((Fintype.card J * ∑ i, finrank F (U i)).choose u) : ℚ) *
        (γ/q)^u) := by
  rw [← number n]
  exact TensorOrders.orders hμ norm hg hq prior cells
    (fun s => dims U s (e s) (dim s) (h s)) u bad found

end CST2.TensorTotal
#print axioms CST2.TensorTotal.dims
#print axioms CST2.TensorTotal.bound
