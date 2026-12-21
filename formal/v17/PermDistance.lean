import PermDraw

/-! Appendix B.4. An explicit maximal coupling, conditional on the
current permutation log. Its first marginal is the true fresh law
and its second is the simulator law. The mismatch mass is exactly
the mass of discarded capacities, including when that mass is zero. -/
open Finset
noncomputable section
namespace CST2.PermDistance
open PermDraw
set_option maxHeartbeats 1600000

variable {R D : Type} [Fintype R] [Fintype D] [DecidableEq R] [DecidableEq D]

def kept (used : Finset (R × D)) (F : Finset D) (x : R × D) : ℚ :=
  real used x - excluded used F x

def gain (used : Finset (R × D)) (F : Finset D) (x : R × D) : ℚ :=
  sim used F x - kept used F x

def delta (used : Finset (R × D)) (F : Finset D) : ℚ :=
  ∑ x, excluded used F x

def tv (used : Finset (R × D)) (F : Finset D) : ℚ :=
  (∑ x, |real used x - sim used F x|)/2

def joint (used : Finset (R × D)) (F : Finset D) (x y : R × D) : ℚ :=
  (if x = y then kept used F x else 0) +
    excluded used F x * gain used F y / delta used F

variable {used : Finset (R × D)} {F : Finset D} {i : ℕ}

theorem excluded_nonneg (used : Finset (R × D)) (F : Finset D) (x : R × D) :
    0 ≤ excluded used F x := by
  unfold excluded
  split
  · exact real_nonneg used x
  · exact le_rfl

theorem kept_nonneg (used : Finset (R × D)) (F : Finset D) (x : R × D) :
    0 ≤ kept used F x := by
  unfold kept excluded
  split
  · rw [sub_self]
  · rw [sub_zero]
    exact real_nonneg used x

theorem capacity_zero (x : R × D) (hx : x.2 ∈ F) : sim used F x = 0 := by
  have hf : x.2 ∉ allowed used F x.1 := fun h => ((mem_allowed _ _ _).mp h).1 hx
  exact ite_eq_right hf

theorem gain_nonneg (h : Valid used F i) (x : R × D) :
    0 ≤ gain used F x := by
  by_cases hx : x.2 ∈ F
  · simp [gain,kept,excluded,capacity_zero x hx,hx]
  · simpa only [gain,kept,excluded,ite_eq_right hx,sub_zero,sub_nonneg] using dominate h x hx

theorem separated (used : Finset (R × D)) (F : Finset D) (x : R × D) :
    excluded used F x * gain used F x = 0 := by
  by_cases hx : x.2 ∈ F
  · simp [gain,kept,excluded,capacity_zero x hx,hx]
  · rw [excluded,ite_eq_right hx,zero_mul]

theorem total_gain (h : Valid used F i) : ∑ x, gain used F x = delta used F := by
  unfold gain kept delta
  rw [sum_sub_distrib,sum_sub_distrib,real_total h,sim_total h]
  ring

theorem tv_exact (h : Valid used F i) : tv used F = delta used F := by
  have hs (x : R × D) : |real used x - sim used F x| =
      excluded used F x + gain used F x := by
    by_cases hx : x.2 ∈ F
    · simp [gain,kept,excluded,hx,capacity_zero x hx,abs_of_nonneg (real_nonneg used x)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (dominate h x hx))]
      unfold gain kept excluded
      rw [ite_eq_right hx,sub_zero,zero_add,neg_sub]
  unfold tv
  simp only [hs,sum_add_distrib,total_gain h]
  change (delta used F + delta used F)/2 = delta used F
  ring

theorem joint_nonneg (h : Valid used F i) (x y : R × D) : 0 ≤ joint used F x y := by
  unfold joint
  refine add_nonneg ?_ (div_nonneg (mul_nonneg (excluded_nonneg _ _ _) (gain_nonneg h _))
    (sum_nonneg fun _ _ => excluded_nonneg _ _ _))
  split
  · exact kept_nonneg used F x
  · exact le_rfl

theorem joint_diag (used : Finset (R × D)) (F : Finset D) (x : R × D) :
    joint used F x x = kept used F x := by
  rw [joint,ite_eq_left rfl,separated,zero_div,add_zero]

/-- Totalized division by zero causes no loss when the residuals vanish. -/
theorem normalize {a d : ℚ} (ha : 0 ≤ a) (hb : a ≤ d) : a*d/d = a := by
  by_cases hd : d = 0
  · have az := le_antisymm (hb.trans_eq hd) ha
    rw [az,zero_mul,zero_div]
  · exact mul_div_cancel_right₀ _ hd

theorem first (h : Valid used F i) (x : R × D) :
    ∑ y, joint used F x y = real used x := by
  have hs : excluded used F x ≤ delta used F :=
    single_le_sum (f := excluded used F) (fun y _ => excluded_nonneg _ _ y) (mem_univ x)
  unfold joint
  rw [sum_add_distrib,← sum_div,← mul_sum,total_gain h,
    normalize (excluded_nonneg _ _ _) hs]
  simp [kept]

theorem second (h : Valid used F i) (y : R × D) :
    ∑ x, joint used F x y = sim used F y := by
  have hs : gain used F y ≤ delta used F := by
    rw [← total_gain h]
    exact single_le_sum (f := gain used F) (fun x _ => gain_nonneg h x) (mem_univ y)
  unfold joint
  rw [sum_add_distrib,← sum_div,← sum_mul,
    show ∑ x, excluded used F x = delta used F from rfl, mul_comm (delta used F),
    normalize (gain_nonneg h _) hs]
  simp [gain]

theorem joint_total (h : Valid used F i) : ∑ x, ∑ y, joint used F x y = 1 := by
  simp only [first h,real_total h]

theorem mismatch (h : Valid used F i) :
    (∑ x, ∑ y, if x = y then 0 else joint used F x y) = tv used F := by
  rw [tv_exact h]
  unfold delta
  apply sum_congr rfl
  intro x _
  have he (y : R × D) : (if x = y then 0 else joint used F x y) =
      joint used F x y - (if x = y then joint used F x x else 0) := by
    by_cases hxy : x = y <;> simp [hxy]
  simp only [he,sum_sub_distrib,first h,joint_diag]
  simp [kept]

theorem tv_bound (h : Valid used F i) :
    tv used F ≤ ((i:ℚ)*Fintype.card R)/((Fintype.card R:ℚ)*Fintype.card D-i+1) := by
  rw [tv_exact h]
  exact excluded_le h

end CST2.PermDistance
#print axioms CST2.PermDistance.excluded_nonneg
#print axioms CST2.PermDistance.kept_nonneg
#print axioms CST2.PermDistance.capacity_zero
#print axioms CST2.PermDistance.gain_nonneg
#print axioms CST2.PermDistance.separated
#print axioms CST2.PermDistance.total_gain
#print axioms CST2.PermDistance.tv_exact
#print axioms CST2.PermDistance.joint_nonneg
#print axioms CST2.PermDistance.joint_diag
#print axioms CST2.PermDistance.normalize
#print axioms CST2.PermDistance.first
#print axioms CST2.PermDistance.second
#print axioms CST2.PermDistance.joint_total
#print axioms CST2.PermDistance.mismatch
#print axioms CST2.PermDistance.tv_bound
