import WorkBudget
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! Appendix B.4. Fresh inputs to an ideal permutation and each
simulator draw. For a reachable forward draw the output rate is
uniform and each rate has a different capacity support. For an inverse
draw all used input capacities are in F, so the support is rectangular.
No independence between queries is used here. -/
open Finset
noncomputable section
namespace CST2.PermDraw
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {R D : Type} [Fintype R] [Fintype D]

structure Valid (used : Finset (R × D)) (F : Finset D) (i : ℕ) : Prop where
  index : used.card + 1 = i
  pos : F.Nonempty
  small : F.card ≤ i
  rate : i-1 < Fintype.card R
  capacity : 2*i ≤ Fintype.card D

variable [DecidableEq R] [DecidableEq D]

def unused (used : Finset (R × D)) : Finset (R × D) := univ \ used

def taken (used : Finset (R × D)) (r : R) : Finset D :=
  (used.filter (fun x => x.1 = r)).image Prod.snd

def allowed (used : Finset (R × D)) (F : Finset D) (r : R) : Finset D :=
  univ \ (F ∪ taken used r)

def real (used : Finset (R × D)) (x : R × D) : ℚ :=
  if x ∈ unused used then 1 / ((unused used).card:ℚ) else 0

def sim (used : Finset (R × D)) (F : Finset D) (x : R × D) : ℚ :=
  if x.2 ∈ allowed used F x.1 then
    1 / ((Fintype.card R:ℚ) * (allowed used F x.1).card)
  else 0

theorem real_nonneg (used : Finset (R × D)) (x : R × D) : 0 ≤ real used x := by
  unfold real
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

theorem sim_nonneg (used : Finset (R × D)) (F : Finset D) (x : R × D) : 0 ≤ sim used F x := by
  unfold sim
  split
  · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact le_rfl

omit [Fintype R] [Fintype D] in
theorem mem_taken (used : Finset (R × D)) (r : R) (d : D) :
    d ∈ taken used r ↔ (r,d) ∈ used := by
  constructor
  · intro hd
    obtain ⟨⟨a,b⟩,h,hb⟩ := mem_image.mp hd
    obtain ⟨hh,ha⟩ := mem_filter.mp h
    change a = r at ha
    change b = d at hb
    exact ha ▸ hb ▸ hh
  · intro hh
    exact mem_image.mpr ⟨(r,d),mem_filter.mpr ⟨hh,rfl⟩,rfl⟩

omit [Fintype R] in
theorem mem_allowed (used : Finset (R × D)) (F : Finset D) (x : R × D) :
    x.2 ∈ allowed used F x.1 ↔ x.2 ∉ F ∧ x ∉ used := by
  simp [allowed, mem_taken]

variable {used : Finset (R × D)} {F : Finset D} {i : ℕ}

omit [DecidableEq D] [DecidableEq R] in
theorem rate_pos (h : Valid used F i) : 0 < (Fintype.card R:ℚ) :=
  Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) h.rate)

theorem row_bounds (h : Valid used F i) (r : R) :
    0 < (allowed used F r).card ∧ (allowed used F r).card + 1 ≤ Fintype.card D := by
  have hu : (taken used r).card ≤ used.card :=
    card_image_le.trans (card_filter_le _ _)
  have ha := card_union_le F (taken used r)
  have hp := card_pos.mpr h.pos
  have hs := card_le_card (show F ⊆ F ∪ taken used r from subset_union_left)
  have hi := h.index
  have hf := h.small
  have hc := h.capacity
  rw [allowed,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem capacity_count (h : Valid used F i) (r : R) :
    Fintype.card R * (allowed used F r).card ≤ (unused used).card := by
  have hi := h.index
  have hr := h.rate
  have hm := Nat.mul_le_mul_left (Fintype.card R) (row_bounds h r).2
  rw [Nat.mul_add, Nat.mul_one] at hm
  rw [unused,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_prod]
  omega

theorem unused_count (h : Valid used F i) :
    ((unused used).card:ℚ) = (Fintype.card R:ℚ)*Fintype.card D - i + 1 := by
  have hs : used.card ≤ Fintype.card R * Fintype.card D := by
    rw [← Fintype.card_prod]
    exact card_le_univ _
  have hi : (used.card:ℚ) + 1 = i := by exact_mod_cast h.index
  rw [unused,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_prod,
    Nat.cast_sub hs,Nat.cast_mul]
  linarith only [hi]

theorem unused_pos (h : Valid used F i) : 0 < ((unused used).card:ℚ) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp ((Nat.cast_pos (α:=ℚ)).mp (rate_pos h))
  exact Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos
    ((Nat.cast_pos (α:=ℚ)).mp (rate_pos h)) (row_bounds h r).1) (capacity_count h r))

theorem real_support (h : Valid used F i) (x : R × D) :
    0 < real used x ↔ x ∉ used := by
  have hp := div_pos (by decide +kernel : (0:ℚ) < 1) (unused_pos h)
  unfold real
  simp only [unused,mem_sdiff,mem_univ,true_and] at hp ⊢
  split <;> simp_all

theorem sim_support (h : Valid used F i) (x : R × D) :
    0 < sim used F x ↔ x.2 ∉ F ∧ x ∉ used := by
  have hp := div_pos (by decide +kernel : (0:ℚ) < 1)
    (mul_pos (rate_pos h) (Nat.cast_pos.mpr (row_bounds h x.1).1))
  unfold sim
  rw [← mem_allowed]
  split <;> simp_all

theorem real_total (h : Valid used F i) : ∑ x, real used x = 1 := by
  unfold real
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    ← mul_div_assoc,mul_one,div_self (unused_pos h).ne']

theorem row_total (h : Valid used F i) (r : R) :
    ∑ d, sim used F (r,d) = 1 / (Fintype.card R:ℚ) := by
  have hp := (Nat.cast_pos (α:=ℚ)).mpr (row_bounds h r).1
  change (∑ d : D, if d ∈ allowed used F r then
    1 / ((Fintype.card R:ℚ)*(allowed used F r).card) else 0) = _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    ← mul_div_assoc,mul_comm (Fintype.card R:ℚ),mul_div_mul_left _ _ hp.ne']

theorem sim_total (h : Valid used F i) : ∑ x, sim used F x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [row_total h, sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc,
    mul_one, div_self (rate_pos h).ne']

/-- In an inverse query, avoiding F already removes every old input. -/
theorem inverse (hused : ∀ y ∈ used, y.2 ∈ F) (x : R × D) :
    sim used F x = if x.2 ∉ F then
      1 / ((Fintype.card R:ℚ) * (univ \ F).card) else 0 := by
  have hs : taken used x.1 ⊆ F := by
    intro d hd
    exact hused (x.1,d) ((mem_taken _ _ _).mp hd)
  simp only [sim,allowed,union_eq_left.mpr hs,mem_sdiff,mem_univ,true_and]

theorem dominate (h : Valid used F i) (x : R × D) (hx : x.2 ∉ F) :
    real used x ≤ sim used F x := by
  unfold real sim
  by_cases hu : x ∈ used
  · simp [unused,hu,mem_allowed]
  have hy : x ∈ unused used := mem_sdiff.mpr ⟨mem_univ _,hu⟩
  rw [ite_eq_left hy, ite_eq_left ((mem_allowed _ _ _).mpr ⟨hx,hu⟩)]
  have hp := mul_pos (rate_pos h) (Nat.cast_pos.mpr (row_bounds h x.1).1)
  apply div_le_div_of_nonneg_left zero_le_one hp
  exact_mod_cast capacity_count h x.1

def excluded (used : Finset (R × D)) (F : Finset D) (x : R × D) : ℚ :=
  if x.2 ∈ F then real used x else 0

theorem excluded_le (h : Valid used F i) :
    ∑ x, excluded used F x ≤
      ((i:ℚ)*Fintype.card R)/((Fintype.card R:ℚ)*Fintype.card D-i+1) := by
  rw [← unused_count h]
  calc
    _ ≤ ∑ x : R × D, if x.2 ∈ F then 1 / ((unused used).card : ℚ) else 0 := by
      refine sum_le_sum fun x _ => ?_
      unfold excluded real
      split
      · split
        · exact le_rfl
        · exact div_nonneg zero_le_one (unused_pos h).le
      · exact le_rfl
    _ = ((F.card:ℚ)*Fintype.card R)/((unused used).card:ℚ) := by
      rw [Fintype.sum_prod_type]
      simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
        card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, mul_comm (Fintype.card R:ℚ)]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.small) (Nat.cast_nonneg _)) (unused_pos h).le

theorem domination (h : Valid used F i) (f : R × D → ℚ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∑ x, real used x * f x) ≤ (∑ x, sim used F x * f x) + ∑ x, excluded used F x := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold excluded
  by_cases hx : x.2 ∈ F
  · rw [ite_eq_left hx]
    exact (mul_le_of_le_one_right (real_nonneg _ _) (hf1 x)).trans
      (le_add_of_nonneg_left (mul_nonneg (sim_nonneg _ _ _) (hf0 x)))
  · rw [ite_eq_right hx,add_zero]
    exact mul_le_mul_of_nonneg_right (dominate h _ hx) (hf0 x)

theorem step (h : Valid used F i) (f : R × D → ℚ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∑ x, real used x * f x) ≤ (∑ x, sim used F x * f x) +
      ((i:ℚ)*Fintype.card R)/((Fintype.card R:ℚ)*Fintype.card D-i+1) :=
  (domination h f hf0 hf1).trans (add_le_add_right (excluded_le h) _)


open WorkBudget

/-- Convert the per-draw loss to the difference of consecutive
cumulative charges, with the denominator fixed by the work bound t. -/
theorem sponge_step {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (ht : t ≤ 2^128) :
    ((i:ℚ)*V)/(V*C-i+1) ≤ sponge t i - sponge t (i-1) := by
  have hv : 0 < V := by decide +kernel
  have hd := denom_pos (hi.trans hit) ht
  have hfix : V*C*(1-zeta t) = V*C-t+1 := by
    rw [zeta, mul_sub, mul_one, mul_div_cancel₀ _ posVC.ne']
    ring
  have hp : 0 < V*C*(1-zeta t) :=
    mul_pos posVC (sub_pos.mpr (zeta_bounds (hi.trans hit) ht).2)
  have hle : V*C*(1-zeta t) ≤ V*C-i+1 := by
    rw [hfix]
    exact add_le_add_left (sub_le_sub_left (Nat.cast_le.mpr hit) _) _
  calc
    _ ≤ ((i:ℚ)*V)/(V*C*(1-zeta t)) :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hv.le) hp hle
    _ = _ := by
      unfold sponge
      rw [← sub_div, Nat.cast_sub hi, Nat.cast_one]
      exact (div_eq_div_iff hp.ne' hd.ne').mpr (by ring)

theorem step_sponge {t : ℕ} (h : Valid used F i) (hit : i ≤ t) (ht : t ≤ 2^128)
    (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
    (f : R × D → ℚ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∑ x, real used x * f x) ≤
      (∑ x, sim used F x * f x) + (sponge t i - sponge t (i-1)) := by
  refine (step h f hf0 hf1).trans (add_le_add_right ?_ _)
  rw [hr,hd,show ((2^1344:ℕ):ℚ) = V by decide +kernel,
      show ((2^256:ℕ):ℚ) = C by decide +kernel]
  exact sponge_step (by have := h.index; omega) hit ht

end CST2.PermDraw
#print axioms CST2.PermDraw.real_nonneg
#print axioms CST2.PermDraw.sim_nonneg
#print axioms CST2.PermDraw.mem_taken
#print axioms CST2.PermDraw.mem_allowed
#print axioms CST2.PermDraw.rate_pos
#print axioms CST2.PermDraw.row_bounds
#print axioms CST2.PermDraw.capacity_count
#print axioms CST2.PermDraw.unused_count
#print axioms CST2.PermDraw.unused_pos
#print axioms CST2.PermDraw.real_support
#print axioms CST2.PermDraw.sim_support
#print axioms CST2.PermDraw.real_total
#print axioms CST2.PermDraw.row_total
#print axioms CST2.PermDraw.sim_total
#print axioms CST2.PermDraw.inverse
#print axioms CST2.PermDraw.dominate
#print axioms CST2.PermDraw.excluded_le
#print axioms CST2.PermDraw.domination
#print axioms CST2.PermDraw.step
#print axioms CST2.PermDraw.sponge_step
#print axioms CST2.PermDraw.step_sponge
