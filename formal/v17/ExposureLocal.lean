import ExposureLines
import ExposureMass

/-! Appendix E.2. Derive the factorial moment condition directly for
the actual scalar and pair charges. The arguments are histograms of
single-coordinate outputs on the original execution space. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.ExposureLocal
open ExposureRule ExposureLines ExposureMass Filtration SetupExposure TensorMoment
set_option maxHeartbeats 190000
set_option maxRecDepth 6500

variable {Ω F : Type} [Fintype Ω] [Field F] [Fintype F] [DecidableEq F] (R : Setoid Ω)

theorem one (z : Ω → F) (W : Submodule F F) (h : Uniform R z W) :
    Local (weight Ω) (1/(Fintype.card F:ℚ)) R (fun y => scalar W (z y)) (finrank F W) := by
  rcases scalar_cases W with rfl | rfl
  · rw [Submodule.finrank_eq_zero.mpr rfl]
    exact TensorCost.zero (fun _ => by simp [scalar]) _ _ _
  · rw [finrank_top,finrank_self]
    apply TensorCost.line (fun x => by unfold scalar; split <;> decide)
    intro x
    apply atom h top_ne_bot x 0
    intro y hy
    have h₀ := (mem_filter.mp hy).2
    exact ⟨mem_fiber.mp (mem_filter.mp hy).1,by simpa [scalar] using h₀⟩

variable (z : Ω → F × F) (W : Submodule F (F × F)) (h : Uniform R z W)

include h in
theorem per_axis (hb : W ≠ ⊥) (ht : W ≠ ⊤) (x : Ω) (i : Fin 3) :
    ∑ y ∈ univ.filter (fun y => R.r x y ∧ pair W (z y) = 1 ∧ z y ∈ axis F i), weight Ω y ≤
      (∑ y ∈ fiber R x, weight Ω y) * (1/(Fintype.card F:ℚ)) := by
  by_cases he : ∃ a, R.r x a ∧ pair W (z a) = 1 ∧ z a ∈ axis F i
  · obtain ⟨a,ha,hc,hi⟩ := he
    apply atom h hb x (z a)
    intro y hy
    obtain ⟨hr,hp,hm⟩ := (mem_filter.mp hy).2
    exact ⟨hr,ExposureLines.unique hb ht i (supported h (R.trans' (R.symm' ha) hr))
      hp hc hm hi⟩
  · have e : univ.filter (fun y => R.r x y ∧ pair W (z y) = 1 ∧ z y ∈ axis F i) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => he ⟨y,(mem_filter.mp hy).2⟩
    rw [e,sum_empty]
    exact mul_nonneg (sum_nonneg fun _ _ => nz _) (div_nonneg zero_le_one (Nat.cast_nonneg _))

def hits (x : Ω) (i : Fin 3) :=
  univ.filter (fun y => R.r x y ∧ pair W (z y) = 1 ∧ z y ∈ axis F i)

omit [Fintype F] in
theorem cover (x : Ω) :
    (∑ y ∈ (fiber R x).filter (fun y => pair W (z y) = 1), weight Ω y) ≤
      ∑ i : Fin 3, ∑ y ∈ hits R z W x i, weight Ω y := by
  have he : (fiber R x).filter (fun y => pair W (z y) = 1) =
      univ.filter (fun y => R.r x y ∧ pair W (z y) = 1) := by
    ext y
    simp
  rw [he]
  unfold hits
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hn (i : Fin 3) (_ : i ∈ (univ : Finset (Fin 3))) :
      0 ≤ if R.r x y ∧ pair W (z y) = 1 ∧ z y ∈ axis F i then weight Ω y else 0 := by
    split
    · exact nz _
    · exact le_rfl
  by_cases hy : R.r x y ∧ pair W (z y) = 1
  · obtain ⟨i,hi⟩ := covered hy.2
    have hi' : R.r x y ∧ pair W (z y) = 1 ∧ z y ∈ axis F i := ⟨hy.1,hy.2,hi⟩
    have hh := single_le_sum hn (mem_univ i)
    rw [ite_eq_left hi'] at hh
    rw [ite_eq_left hy]
    exact hh
  rw [ite_eq_right hy]
  exact sum_nonneg hn

include h in
theorem three (hb : W ≠ ⊥) (ht : W ≠ ⊤) (x : Ω) :
    (∑ i : Fin 3, ∑ y ∈ hits R z W x i, weight Ω y) ≤
      (∑ y ∈ fiber R x, weight Ω y) * (3/(Fintype.card F:ℚ)) := by
  calc
    _ ≤ ∑ _ : Fin 3, ((∑ y ∈ fiber R x, weight Ω y) * (1/(Fintype.card F:ℚ))) :=
      sum_le_sum (fun i _ => per_axis R z W h hb ht x i)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
      ring

include h in
theorem thin (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    Local (weight Ω) (3/(Fintype.card F:ℚ)) R (fun y => pair W (z y)) 1 :=
  TensorCost.line (c := fun y => pair W (z y)) (μ := weight Ω) (R := R)
    (γ := 3) (q := (Fintype.card F:ℚ)) (fun y => ExposureLines.cap W ht (z y))
    (fun x => (cover R z W x).trans (three R z W h hb ht x))

include h in
theorem two :
    Local (weight Ω) (3/(Fintype.card F:ℚ)) R (fun y => pair W (z y)) (finrank F W) := by
  by_cases hb : W = ⊥
  · rw [Submodule.finrank_eq_zero.mpr hb]
    exact TensorCost.zero (fun _ => by simp [pair,hb]) _ _ _
  by_cases ht : W = ⊤
  · subst W
    rw [finrank_top,finrank_prod,finrank_self]
    simp only [pair,ite_eq_right hb,ite_true]
    apply TensorPlane.uniform nz
    intro x v
    have hh := mass_full h x v
    rw [Fintype.card_prod,Nat.cast_mul,← sq] at hh
    exact hh
  rw [line_dim W hb ht]
  exact thin R z W h hb ht

end CST2.ExposureLocal
#print axioms CST2.ExposureLocal.one
#print axioms CST2.ExposureLocal.per_axis
#print axioms CST2.ExposureLocal.cover
#print axioms CST2.ExposureLocal.three
#print axioms CST2.ExposureLocal.thin
#print axioms CST2.ExposureLocal.two
