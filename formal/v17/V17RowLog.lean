import V17RowCap
import V17Row

/-! Logarithmic lower score. The projection penalty is charged on
equality of the first two projected messages even if the third differs. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
open V16Lists V17Core Real

variable {F : Type} [Field F] [Fintype F] {a : Sheet}

theorem rounding (a : Sheet) (q : ℕ) (hq : q ≤ 2^62) (h : 1 < q) :
    (2 - 3*(beta a:ℝ)) * log q ≤ log (ceiling a:ℝ) := by
  have lt : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hu : log q ≤ 62 * log 2 := by
    have hi := Real.log_le_log lt (show (q:ℝ) ≤ 2^62 by exact_mod_cast hq)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hi
  have hl : (a.theta64:ℝ) * 62 ≤ 64 * (((62*a.theta64+63)/64:ℕ):ℝ) := by
    exact_mod_cast (show a.theta64 * 62 ≤ 64 * ((62*a.theta64+63)/64) by omega)
  have nn : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold beta ceiling
  push_cast
  rw [Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_right hl nn,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) a.theta64)]

omit [Fintype F] in
theorem same_of_flat (x : Fin a.n → F) (r : Row F a.n a.d) (u v w : Fin a.k → F)
    (h : flat (view x (v-u) r.1) (view x (w-u) r.1)) : same a x r u v := by
  funext j
  exact sub_eq_zero.mp ((MotherRoot.row_sub _ _ _).symm.trans (congrFun h.1 j))

theorem lower (ok : Ready a) (h : 1 < Fintype.card F) (hq : Fintype.card F ≤ 2^62)
    (x : Fin a.n → F) (r : Row F a.n a.d) (u v w : Fin a.k → F) :
    loss a x r u v w * log (Fintype.card F) ≤
      Real.log (weight a x u v w r:ℝ) := by
  have lp : 0 ≤ log (Fintype.card F) :=
    log_nonneg (show (1:ℝ) ≤ Fintype.card F by exact_mod_cast h.le)
  have nn : 0 ≤ (beta a:ℝ) := by exact_mod_cast ok.weight
  have pen : 0 ≤ (if same a x r u v then 3*(beta a:ℝ) else 0) := by
    split <;> positivity
  unfold weight
  by_cases hw : wide (v-u) (w-u)
  · have hd : ¬dup u v := fun he => different hw (sub_eq_zero.mpr he)
    have hm : ¬missed u v w := fun he => he (.inr hw)
    rw [ite_eq_left hw,loss,ite_eq_right hd,ite_eq_right hm,sub_zero,sub_zero]
    by_cases hf : flat (view x (v-u) r.1) (view x (w-u) r.1)
    · rw [ite_eq_left hf,ite_eq_left (same_of_flat x r u v w hf)]
      exact rounding _ _ hq h
    · rw [ite_eq_right hf]
      push_cast
      rw [Real.log_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ pen) lp
  rw [ite_eq_right hw,loss]
  by_cases both : v = u ∧ w = u
  · have hm : missed u v w := fun he => he.elim (fun h' => h'.2 both.2) hw
    have hd : dup u v := both.1
    rw [ite_eq_left both,ite_eq_left hd,ite_eq_left hm,Rat.cast_one,log_one]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [pen]) lp
  rw [ite_eq_right both,Rat.cast_natCast]
  refine le_trans (mul_le_mul_of_nonneg_right (show _ ≤ (1:ℝ) from ?_) lp) (one_mul _).le
  by_cases hd : dup u v
  · rw [ite_eq_left hd]
    have hm : ¬missed u v w := fun he => he (.inl ⟨hd,fun hw' => both ⟨hd,hw'⟩⟩)
    rw [ite_eq_right hm]
    linarith only [pen]
  · have hm : missed u v w := fun he => he.elim (fun h' => hd h'.1) hw
    rw [ite_eq_right hd,ite_eq_left hm]
    linarith only [pen]

end CST2.V17Row
