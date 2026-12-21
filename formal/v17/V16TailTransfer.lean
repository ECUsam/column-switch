import V16Races
import LimbProduct
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Tensorization of the one-row capped law. This deliberately bounds
the mass of completed outputs without conditioning on termination. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16TailTransfer
open ProductAverage LimbSampling LimbProduct
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

variable {B X W : Type} [Fintype B] [Nonempty B] [Fintype X]
  [Fintype W] [Nonempty W] {n : ℕ}

theorem all_rows (P : Fin n → B → Prop) (p : ℚ) (h : ∀ i, prob (P i) ≤ p) :
    prob (fun w : Fin n → B => ∀ i, P i (w i)) ≤ p^n := by
  let R := fun i => univ.filter (P i)
  let T := univ.filter (fun w : Fin n → B => ∀ i, P i (w i))
  let f : T → ∀ i, ↥(R i) := fun w i => ⟨w.val i,mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp w.property).2 i⟩⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  have count := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_pi] at count
  simp only [Fintype.card_coe] at count
  have ht : @filter _ (fun w : Fin n → B => ∀ i, P i (w i))
      (fun _ => Classical.propDecidable _) univ = T := by ext w; simp [T]
  have hb : (0:ℚ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hu : (0:ℚ) < Fintype.card (Fin n → B) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hu).mpr
  rw [ht]
  refine (Nat.cast_le.mpr count).trans ?_
  rw [Nat.cast_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← mul_pow]
  calc
    _ ≤ ∏ _ : Fin n, p * Fintype.card B :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (div_le_iff₀ hb).mp (h i))
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem completed_table (parse : B → Option X)
    (h : ∀ x, prob (fun u => parse u = some x) ≤ 1/(Fintype.card X:ℚ))
    (A : (Fin n → X) → Prop) :
    prob (fun w : Fin n → B => ∃ t, (∀ i, parse (w i) = some (t i)) ∧ A t) ≤ prob A := by
  let S := univ.filter A
  refine (V16Races.family S _ (fun t w => ∀ i, parse (w i) = some (t i))
    ((1/(Fintype.card X:ℚ))^n) ?_ ?_).trans ?_
  · rintro w ⟨t,ht,ha⟩
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,ha⟩,ht⟩
  · intro t _
    exact all_rows (fun i u => parse u = some (t i)) _ (fun i => h (t i))
  · rw [prob,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow,one_pow,
      ← mul_div_assoc,mul_one]

theorem atom (s : Schedule W X) (m : ℕ) (x : X) :
    prob (fun u => run m (program s) u = some x) ≤ 1/(Fintype.card X:ℚ) := by
  refine (LimbProduct.transfer s m _ (fun y => y = x) (fun _ h => ⟨x,h,rfl⟩)).trans ?_
  have hs : @filter _ (fun y : X => y = x) (fun _ => Classical.propDecidable _) univ
      = {x} := by ext y; simp
  rw [prob,hs,card_singleton,Nat.cast_one]

end CST2.V16TailTransfer
