import ExposureShift
import ExposureRule
import ExposureOrder

/-! Uniformity in each actual history cell, followed by the local
moment and all-steps charge interfaces used in the exposure experiment.
Only the range of the linear seed map is required. Large kernels
contribute the same multiplicity on every point of a fiber. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureHistory
open Tensor TensorMask TensorMoment Filtration ExposureLocal
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400

variable {F S V Ω : Type} [Field F] [AddCommGroup V] [Module F V]

theorem equal_cells [Fintype Ω] (R : Setoid Ω) (z : Ω → V) (W : Submodule F V)
    (subset : ∀ x y, R.r x y → z y - z x ∈ W)
    (translate : ∀ v ∈ W, ∃ t : Ω ≃ Ω, ∀ y, R.r y (t y) ∧ z (t y) = z y + v) :
    Uniform R z W := by
  intro x
  refine ⟨((fiber R x).filter (fun y => z y = z x)).card,?_⟩
  intro v
  by_cases hv : v - z x ∈ W
  · rw [ite_eq_left hv]
    obtain ⟨t,ht⟩ := translate _ hv
    symm
    apply card_equiv t
    intro y
    have he : R.r x y ↔ R.r x (t y) :=
      ⟨fun h => R.trans' h (ht y).1,fun h => R.trans' h (R.symm' (ht y).1)⟩
    rw [mem_filter,mem_filter,mem_fiber,mem_fiber,he,(ht y).2]
    apply and_congr_right
    intro _
    constructor
    · intro e
      rw [e,add_sub_cancel]
    · intro e
      apply add_right_cancel (b := v - z x)
      rw [e,add_sub_cancel]
  · rw [ite_eq_right hv,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hr,hz⟩ := mem_filter.mp hy
    exact hv (hz ▸ subset x y (mem_fiber.mp hr))

variable [AddCommGroup S] [Module F S] {m n : ℕ}
  (e : Ω ≃ Rows S m n) (L : Word Bool n → S →ₗ[F] V)
  (U : Word Bool n → Submodule F V) (c : Submodule F V → V → ℕ)

theorem sum_charge (s : Word Bool n) (x : Ω) :
    TensorMoment.total (charge e L U c s) (m*2^n) x =
      ExposureOrder.cost U c (fun p => out e L p.1 p.2 x) s :=
  ExposureOrder.transfer U c _ s (slot m s) _ x (fun i => charge_eq e L U c s i x)

variable [Fintype Ω]

theorem uniform (odd : (2:F) ≠ 0) (hrange : ∀ j, LinearMap.range (L j) = U j)
    (s : Word Bool n) (i : Fin (m*2^n)) :
    Uniform (history e L s i.val) (out e L (slot m s i).1 (slot m s i).2)
      (direction U (slot m s i).2 s) :=
  equal_cells _ _ _ (support e L U odd hrange s i) (adjustment e L U odd hrange s i)

theorem localBound (β : ℚ) (odd : (2:F) ≠ 0) (hrange : ∀ j, LinearMap.range (L j) = U j)
    (law : ∀ (R : Setoid Ω) (z : Ω → V) (W : Submodule F V), Uniform R z W →
      Local (SetupExposure.weight Ω) β R (fun y => c W (z y)) (finrank F W))
    (s : Word Bool n) (k : ℕ) (hk : k < m*2^n) :
    Local (SetupExposure.weight Ω) β (history e L s k) (charge e L U c s k) (dimension m U s k) := by
  let i : Fin (m*2^n) := ⟨k,hk⟩
  have he := funext (charge_eq e L U c s i)
  change Local _ _ _ (charge e L U c s i.val) (dimension m U s i.val)
  rw [he,dimension_eq]
  exact law _ _ _ (uniform e L U odd hrange s i)

end CST2.ExposureHistory
#print axioms CST2.ExposureHistory.equal_cells
#print axioms CST2.ExposureHistory.sum_charge
#print axioms CST2.ExposureHistory.uniform
#print axioms CST2.ExposureHistory.localBound
