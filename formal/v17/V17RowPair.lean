import V17RowAvg
import V16Lists

/-! Distinct representatives can coincide only on the zero set of
their nonzero difference. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

open V16Lists

variable {F : Type} [Field F] {k n d : ℕ}

theorem mixed_sub (x : Fin n → F) (v u : Fin k → F) (r : Row F n d) :
    mixed x (v-u) r = mixed x v r - mixed x u r := by
  simp only [mixed,MotherRoot.row_sub,sub_mul,sum_sub_distrib]

variable [Fintype F] {a : Sheet} [NeZero a.n]

def pairWeight (u v : Fin k → F) : ℚ := if v = u then 1 else Fintype.card F

theorem pair (ok : Ready a) (hq : Fintype.card F ≤ 2^62)
    (x : Fin a.n → F) (hx : Function.Injective x) (u v : Fin a.k → F) :
    avg (fun r : Row F a.n a.d =>
      if mixed x u r = mixed x v r then pairWeight u v else 0) ≤ 2 := by
  rw [indicator]
  by_cases h : v = u
  · rw [pairWeight,ite_eq_left h,mul_one]
    exact (prob_one _).trans (by decide +kernel)
  rw [pairWeight,ite_eq_right h]
  have he : (fun r : Row F a.n a.d => mixed x u r = mixed x v r) =
      (fun r => mixed x (v-u) r = 0) := by
    funext r
    rw [mixed_sub,sub_eq_zero]
    exact propext eq_comm
  rw [he]
  have pos : (0:ℚ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  refine (mul_le_mul_of_nonneg_right (tap x hx _ (sub_ne_zero.mpr h) a.d) pos.le).trans ?_
  rw [add_mul,one_div,inv_mul_cancel₀ pos.ne',mul_comm _ (Fintype.card F:ℚ)]
  have le : (Fintype.card F:ℚ) ≤ 2^62 := by exact_mod_cast hq
  have rate : 0 ≤ rho a ^ a.d := by unfold rho; positivity
  have charge := (mul_le_mul_of_nonneg_right le rate).trans ok.collision
  exact (add_le_add_right charge 1).trans (by decide +kernel)

end CST2.V17Row
