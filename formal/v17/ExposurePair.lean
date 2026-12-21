import ExposureOrder
import ExposureRule

/-! E.2. A high-score triple violates one order threshold. Bounds on
the scalar differences enter only here, without conditioning the local
probability space on a scalar success event. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposurePair
open Tensor TensorMask ExposureOrder TensorPlane
set_option maxHeartbeats 2600000

variable {F J : Type} [Field F] [DecidableEq F] [Fintype J] {n Z D : ℕ}
  (U : Word Bool n → Submodule F (F × F)) (z : J × Word Bool n → F × F)

structure Limits (Z : ℕ) : Prop where
  fst : (∑ a, if (z a).1 = 0 then 1 else 0) ≤ Z
  snd : (∑ a, if (z a).2 = 0 then 1 else 0) ≤ Z
  diag : (∑ a, if (z a).1 = (z a).2 then 1 else 0) ≤ Z

omit [DecidableEq F] in
theorem compare (W : Submodule F (F × F)) (P : F × F → Prop) [DecidablePred P]
    (inc : ∀ v ∈ W, P v) :
    (∑ a, if z a ∈ W then 1 else 0) ≤ ∑ a, if P (z a) then 1 else 0 := by
  apply sum_le_sum
  intro a _
  by_cases ha : z a ∈ W
  · simp [ha,inc _ ha]
  · simp [ha]

theorem lost (caps : Limits z Z) {W : Submodule F (F × F)} (hs : ExposureRule.special W) :
    (∑ a, if z a ∈ W then 1 else 0) ≤ Z := by
  rcases hs with h | h | h
  · exact (compare z W (fun v => v.1 = 0) h).trans caps.fst
  · exact (compare z W (fun v => v.2 = 0) h).trans caps.snd
  · exact (compare z W (fun v => v.1 = v.2) h).trans caps.diag

theorem line (h : 2*Z ≤ D) (caps : Limits z Z) (bad : D < ∑ a, score (z a))
    (W : Submodule F (F × F)) (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    D+1 ≤ 2 * ∑ a, ExposureRule.pair W (z a) := by
  by_cases hs : ExposureRule.special W
  · have e : (∑ a, score (z a)) ≤
        (∑ a, ExposureRule.pair W (z a)) + (∑ a, if z a ∈ W then 1 else 0) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro a _
      simp only [ExposureRule.pair,ite_eq_right hb,ite_eq_right ht,ite_eq_left hs]
      omega
    have le := lost z caps hs
    omega
  · refine le_trans bad ?_
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    simp only [ExposureRule.pair,ite_eq_right hb,ite_eq_right ht,ite_eq_right hs]
    have := cap (z a)
    split <;> omega

theorem pair (h : 2*Z ≤ D) (caps : Limits z Z) (bad : D < ∑ a, score (z a)) :
    ∃ s, target 2 n D (∑ i, finrank F (U i)) ≤ cost U ExposureRule.pair z s := by
  apply witness U ExposureRule.pair z (by decide)
  intro W
  by_cases hb : W = ⊥
  · subst W
    simp
  by_cases ht : W = ⊤
  · subst W
    simp only [finrank_top,finrank_prod,finrank_self,ExposureRule.pair,
      ite_eq_right top_ne_bot,ite_true]
    omega
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top,finrank_prod,finrank_self] at lt
  have le := Submodule.one_le_finrank_iff.mpr hb
  rw [show finrank F W = 1 by omega,mul_one]
  exact line z h caps bad W hb ht

end CST2.ExposurePair
#print axioms CST2.ExposurePair.compare
#print axioms CST2.ExposurePair.lost
#print axioms CST2.ExposurePair.line
#print axioms CST2.ExposurePair.pair
