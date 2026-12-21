import TensorBranch
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! E.1. The exposure mask is a permutation in each argument. Counting
paths with multiplicity gives the same multiset of directions in both
axes of the array. Conservation of dimension holds at every depth. -/
open Finset Module
noncomputable section
namespace CST2.TensorMask
open Tensor
set_option maxHeartbeats 2400000

variable {n : ℕ}

theorem mask_comm (a s : Word Bool n) : mask a s = mask s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool × Word Bool n at a s
    exact Prod.ext (Bool.xor_comm _ _) (ih a.2 s.2)

theorem twice (a s : Word Bool n) : mask (mask a s) s = a := by
  induction n with
  | zero =>
    change Unit at a
    cases a
    rfl
  | succ n ih =>
    change Bool × Word Bool n at a s
    have he (b c : Bool) : Bool.xor (Bool.xor b c) c = b := by cases b <;> cases c <;> rfl
    exact Prod.ext (he a.1 s.1) (ih a.2 s.2)

/-- Sending a physical address to its position in the masked order is
an involution. The same map sends a position back to its address. -/
def order (s : Word Bool n) : Word Bool n ≃ Word Bool n :=
  ⟨fun a => mask a s,fun a => mask a s,fun a => twice a s,fun a => twice a s⟩

theorem orders_distinct : Function.Injective (order (n := n)) := by
  intro s t h
  have eq : mask s s = mask s t := DFunLike.congr_fun h s
  rw [mask_comm s t] at eq
  exact (order s).injective eq

theorem number (n : ℕ) : Fintype.card (Word Bool n) = 2^n := by
  rw [word_card,Fintype.card_bool]

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  (U : Word Bool n → Submodule F V)
variable {R : Type} [AddCommMonoid R]

theorem each_order (s : Word Bool n) (f : Submodule F V → R) :
    ∑ a, f (direction U a s) = ∑ j, f (path U j) :=
  Fintype.sum_equiv (order s) _ _ (fun _ => rfl)

theorem each_address (a : Word Bool n) (f : Submodule F V → R) :
    ∑ s, f (direction U a s) = ∑ j, f (path U j) := by
  refine Fintype.sum_equiv (order a) _ _ ?_
  intro s
  change f (path U (mask a s)) = f (path U (mask s a))
  rw [mask_comm]

theorem multiset (s a : Word Bool n) :
    (∑ i, ({direction U i s} : Multiset (Submodule F V))) =
      (∑ j, ({path U j} : Multiset (Submodule F V))) ∧
    (∑ t, ({direction U a t} : Multiset (Submodule F V))) =
      (∑ j, ({path U j} : Multiset (Submodule F V))) :=
  ⟨each_order U s (fun W => ({W} : Multiset (Submodule F V))),each_address U a (fun W => ({W} : Multiset (Submodule F V)))⟩

variable [FiniteDimensional F V]

theorem split_dimension (A : Word Bool (n+1) → Submodule F V) (i : Word Bool n) :
    finrank F (branch A false i) + finrank F (branch A true i) =
      finrank F (A (false,i)) + finrank F (A (true,i)) :=
  Submodule.finrank_sup_add_finrank_inf_eq (A (false,i)) (A (true,i))

theorem total :
    ∑ j, finrank F (path U j) = ∑ i, finrank F (U i) := by
  induction n with
  | zero =>
    have h (j : Word Bool 0) : path U j = U j := by
      change Unit at j
      cases j
      rfl
    exact sum_congr rfl fun j _ => congrArg (fun W : Submodule F V => finrank F W) (h j)
  | succ n ih =>
    change (∑ j : Bool × Word Bool n, finrank F (path U j)) =
      ∑ i : Bool × Word Bool n, finrank F (U i)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool]
    change (∑ j, finrank F (path (branch U true) j)) +
      (∑ j, finrank F (path (branch U false) j)) = _
    rw [ih,ih,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [add_comm,split_dimension,add_comm]

theorem sum_order (s : Word Bool n) :
    ∑ a, finrank F (direction U a s) = ∑ i, finrank F (U i) :=
  (each_order U s (fun W => finrank F W)).trans (total U)

theorem sum_address (a : Word Bool n) :
    ∑ s, finrank F (direction U a s) = ∑ i, finrank F (U i) :=
  (each_address U a (fun W => finrank F W)).trans (total U)

end CST2.TensorMask
#print axioms CST2.TensorMask.mask_comm
#print axioms CST2.TensorMask.twice
#print axioms CST2.TensorMask.orders_distinct
#print axioms CST2.TensorMask.number
#print axioms CST2.TensorMask.each_order
#print axioms CST2.TensorMask.each_address
#print axioms CST2.TensorMask.multiset
#print axioms CST2.TensorMask.split_dimension
#print axioms CST2.TensorMask.total
#print axioms CST2.TensorMask.sum_order
#print axioms CST2.TensorMask.sum_address
