import ProductAverage
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-! Appendix B.2. The opening may be chosen retrospectively and openings
can share keys. Charge a key only once, with its entire stream resampled.
The other coordinates can include unread ancestors, reused exactly. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.FreshKey
open ProductAverage Filtration

variable {K : Type} [DecidableEq K] {Y : K → Type}

/-- Exchange one stream with an independent copy. -/
def exchange (Y : K → Type) (k : K) :
    ((∀ i, Y i) × Y k) ≃ ((∀ i, Y i) × Y k) where
  toFun x := (update x.1 k x.2, x.1 k)
  invFun x := (update x.1 k x.2, x.1 k)
  left_inv x := by simp
  right_inv x := by simp

variable [Fintype K] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

/-- A second uniform draw in coordinate k preserves the uniform law. -/
theorem resample (k : K) (f : (∀ i, Y i) → ℚ) :
    ∑ w, ((∑ y, f (update w k y)) / Fintype.card (Y k)) = ∑ w, f w := by
  have h := Fintype.sum_equiv (exchange Y k)
    (fun x => f (update x.1 k x.2)) (fun x => f x.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [← sum_div, h]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'

/-- Only first-use eligibility has to be invariant under resampling.
The event itself may depend on the entire continuation. -/
theorem single (k : K) (q A : (∀ i, Y i) → Prop) (c : (∀ i, Y i) → ℚ)
    (hq : ∀ w y, q (update w k y) ↔ q w)
    (hlocal : ∀ w, q w → prob (fun y => A (update w k y)) ≤ c w) :
    ∑ w, ind (fun u => q u ∧ A u) w ≤ ∑ w, if q w then c w else 0 := by
  rw [← resample k (ind (fun u => q u ∧ A u))]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : q w
  · simpa [ind, hq, hw, prob] using hlocal w hw
  · simp [ind, hq, hw]

/-- Pointwise coverage, with a different witnessing key allowed on
every tape. Conditional charges are evaluated before the key's draw. -/
theorem charge (B : (∀ i, Y i) → Prop)
    (q A : (∀ i, Y i) → K → Prop) (c : (∀ i, Y i) → K → ℚ)
    (hcover : ∀ w, B w → ∃ k, q w k ∧ A w k)
    (hq : ∀ w k y, q (update w k y) k ↔ q w k)
    (hlocal : ∀ w k, q w k → prob (fun y => A (update w k y) k) ≤ c w k) :
    prob B ≤ (∑ w : ∀ i, Y i, (∑ k, if q w k then c w k else 0)) /
      Fintype.card (∀ i, Y i) := by
  have hb : prob B = (∑ w, ind B w) / Fintype.card (∀ i, Y i) := by
    simp [prob,ind]
  rw [hb]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let f := fun w k => ind (fun u => q u k ∧ A u k) w
  have hnon (w : ∀ i, Y i) (k : K) : 0 ≤ f w k := by
    unfold f ind
    split <;> simp
  calc
    _ ≤ ∑ w, ∑ k, f w k := by
      refine sum_le_sum (fun w _ => ?_)
      by_cases hw : B w
      · obtain ⟨k,hk⟩ := hcover w hw
        have he : ind B w = f w k := by simp [f,ind,hw,hk.1,hk.2]
        rw [he]
        exact single_le_sum (fun j _ => hnon w j) (mem_univ k)
      · rw [ind, ite_eq_right hw]
        exact sum_nonneg (fun j _ => hnon w j)
    _ ≤ ∑ k, ∑ w, if q w k then c w k else 0 := by
      rw [sum_comm]
      exact sum_le_sum fun k _ => single k (fun w => q w k)
        (fun w => A w k) (fun w => c w k)
        (fun w => hq w k) (fun w => hlocal w k)
    _ = _ := sum_comm

end CST2.FreshKey
#print axioms CST2.FreshKey.resample
#print axioms CST2.FreshKey.single
#print axioms CST2.FreshKey.charge
