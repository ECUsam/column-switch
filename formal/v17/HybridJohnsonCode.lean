import HybridJohnson
import HybridJohnsonDomain

/-! The actual scalar ListBound used for a partially visible table. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridJohnson
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {F I J : Type} [Field F] [Fintype F] [Fintype J] [Fintype I]

/-- The scalar list is strictly shorter than the conservative input
16,385 used in the fixed two-anchor fee. -/
theorem strict (e : Fin 16384 ≃ J) (α : I → F) (hα : Function.Injective α)
    (hn : Fintype.card I ≤ 65536) :
    ListBound F (generator e α) 32768 16384 := by
  intro y
  let D := generator e α
  let s := (maps F (J → F) F).filter (fun v => 32768 ≤ (supp D y v).card)
  have h : s.card < 16385 := by
    refine integer_cap s (supp D y) hn (fun v hv => (mem_filter.mp hv).2) ?_
    exact fun v _ w _ hvw => pairwise e α hα y v w hvw
  exact Nat.le_of_lt_succ h

theorem scalar (e : Fin 16384 ≃ J) (α : I → F) (hα : Function.Injective α)
    (hn : Fintype.card I ≤ 65536) :
    ListBound F (generator e α) 32768 16385 :=
  fun y => (strict e α hα hn y).trans (by decide +kernel)

/-- Full subgroup, or any puncturing indexed by a subset of exponent indices. -/
theorem subgroup (e : Fin 16384 ≃ J) (ζ : F) (hz : IsPrimitiveRoot ζ 65536)
    (slot : I ↪ Fin 65536) :
    ListBound F (generator e (fun i => ζ ^ (slot i).val)) 32768 16385 := by
  refine scalar e _ ((MotherRoot.powers ζ hz).comp slot.injective) ?_
  exact (Fintype.card_le_of_injective _ slot.injective).trans_eq (Fintype.card_fin _)


theorem bear (e : Fin 16384 ≃ J) (slot : I ↪ Fin 65536)
    {p : ℕ} [CharP F p] (hp : p = 2013265921 ∨ p = 2130706433) :
    ListBound F (generator e (fun i => root F p ^ (slot i).val)) 32768 16385 :=
  subgroup e (root F p) (primitive F p hp) slot

end CST2.HybridJohnson
#print axioms CST2.HybridJohnson.strict
#print axioms CST2.HybridJohnson.scalar
#print axioms CST2.HybridJohnson.subgroup
#print axioms CST2.HybridJohnson.bear
