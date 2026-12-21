import TensorTotal
import TensorCost
import Mathlib.Tactic.Ring

/-! E.2. A deterministic comparison before taking probabilities. A
single mask works for the concatenation of all physical output rows.
The direction multiset is used with repetitions. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureOrder
open Tensor TensorMask
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

variable {n l : ℕ} {J F V : Type} [Fintype J] [Field F] [AddCommGroup V] [Module F V]
  (U : Word Bool n → Submodule F V) (c : Submodule F V → V → ℕ)
  (z : J × Word Bool n → V)

def cost (s : Word Bool n) : ℕ :=
  ∑ a, c (direction U a.2 s) (z a)

def target (d n τ M : ℕ) : ℕ := ((τ+1)*M + d*2^n - 1)/(d*2^n)

theorem transfer {Ω : Type} (s : Word Bool n) (e : Fin l ≃ J × Word Bool n)
    (charge : ℕ → Ω → ℕ) (x : Ω)
    (h : ∀ i : Fin l, charge i.val x = c (direction U (e i).2 s) (z (e i))) :
    TensorMoment.total charge l x = cost U c z s := by
  rw [TensorMoment.total,← Fin.sum_univ_eq_sum_range (fun k => charge k x)]
  exact Fintype.sum_equiv e _ _ h

theorem exchange :
    ∑ s, cost U c z s = ∑ j, ∑ a, c (path U j) (z a) := by
  unfold cost
  rw [sum_comm]
  calc
    _ = ∑ a, ∑ j, c (path U j) (z a) :=
      sum_congr rfl fun a _ => each_address U a.2 (fun W => c W (z a))
    _ = _ := sum_comm

theorem round {N r a : ℕ} (hr : 0 < r) (h : N ≤ r*a) : (N+r-1)/r ≤ a := by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hr,Nat.succ_mul,mul_comm a r]
  omega

theorem some_order {d τ M : ℕ} (hd : 0 < d)
    (h : (τ+1)*M ≤ d * ∑ s, cost U c z s) :
    ∃ s, target d n τ M ≤ cost U c z s := by
  have hn : (univ : Finset (Word Bool n)).Nonempty :=
    card_pos.mp (by rw [card_univ,number]; exact pow_pos (by decide) _)
  obtain ⟨s,_,hs⟩ := exists_max_image univ (cost U c z) hn
  refine ⟨s,round (Nat.mul_pos hd (pow_pos (by decide) _)) (h.trans ?_)⟩
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have e := sum_le_sum hs
  rwa [sum_const,card_univ,number,nsmul_eq_mul,Nat.cast_id] at e

variable [FiniteDimensional F V]

theorem witness {d τ : ℕ} (hd : 0 < d)
    (h : ∀ W : Submodule F V, (τ+1)*finrank F W ≤ d * ∑ a, c W (z a)) :
    ∃ s, target d n τ (∑ i, finrank F (U i)) ≤ cost U c z s := by
  apply some_order U c z hd
  rw [exchange,← TensorMask.total U,mul_sum,mul_sum]
  exact sum_le_sum fun j _ => h (path U j)

end CST2.ExposureOrder
#print axioms CST2.ExposureOrder.transfer
#print axioms CST2.ExposureOrder.exchange
#print axioms CST2.ExposureOrder.round
#print axioms CST2.ExposureOrder.some_order
#print axioms CST2.ExposureOrder.witness
