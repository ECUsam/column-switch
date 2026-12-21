import V17Row

/-! A fixed triple contributes on exactly one response when the three
mixed symbols agree. Average the row bound under three copies of the prior. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
open V16Lists V17Core Real

variable {F : Type} [Field F] [Fintype F] {a : Sheet}

def W (a : Sheet) (x : Fin a.n → F) (r : Row F a.n a.d) (y : F) (u v w : Fin a.k → F) : ℝ :=
  if response a x r y u ∧ response a x r y v ∧ response a x r y w then
    (weight a x u v w r:ℝ) else 0

def Z (a : Sheet) (x : Fin a.n → F) (r : Row F a.n a.d) (y : F) (m : (Fin a.k → F) → ℝ) : ℝ :=
  ∑ u, m u * ∑ v, m v * ∑ w, m w * W a x r y u v w

theorem wnn (a : Sheet) (x : Fin a.n → F) (r : Row F a.n a.d) (y : F) (u v w : Fin a.k → F) :
    0 ≤ W a x r y u v w := by
  unfold W
  split
  · exact_mod_cast (positive a x u v w r).le
  · exact le_rfl

theorem znn (a : Sheet) (x : Fin a.n → F) (m : Prior (Fin a.k → F)) (r : Row F a.n a.d) (y : F) :
    0 ≤ Z a x r y m.val :=
  sum_nonneg fun _ _ => mul_nonneg (m.pos _).le (sum_nonneg fun _ _ =>
    mul_nonneg (m.pos _).le (sum_nonneg fun _ _ => mul_nonneg (m.pos _).le (wnn _ _ _ _ _ _ _)))

theorem mass (a : Sheet) (x : Fin a.n → F) (r : Row F a.n a.d) (u v w : Fin a.k → F) :
    ∑ y, W a x r y u v w = (V17Row.score a x u v w r:ℝ) := by
  rw [sum_eq_single (mixed x u r)]
  · unfold W V17Row.score
    by_cases h : hit a x u v w r
    · rw [ite_eq_left h,ite_eq_left (show response a x r (mixed x u r) u ∧
          response a x r (mixed x u r) v ∧ response a x r (mixed x u r) w from
            ⟨rfl,h.1.symm,h.2.symm⟩)]
    · rw [ite_eq_right h,ite_eq_right (show ¬(response a x r (mixed x u r) u ∧
          response a x r (mixed x u r) v ∧ response a x r (mixed x u r) w) from
            fun he => h ⟨Eq.symm he.2.1,Eq.symm he.2.2⟩),Rat.cast_zero]
  · intro y _ hy
    exact ite_eq_right (fun h => hy (Eq.symm h.1))
  · simp

theorem prior_bound {X B Y : Type} [Fintype X] [Fintype B] [Fintype Y]
    (v : Prior X) (g : B → Y → X → ℝ) {c : ℝ} (hn : 0 ≤ c)
    (h : ∀ x, ∑ b, ∑ y, g b y x ≤ c) :
    ∑ b, ∑ y, ∑ x, v.val x * g b y x ≤ c := by
  simp_rw [show ∀ b, (∑ y, ∑ x, v.val x * g b y x) = ∑ x, ∑ y, v.val x * g b y x
    from fun _ => sum_comm]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, v.val x * c := by
      apply sum_le_sum
      intro x _
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h x) (v.pos x).le
    _ ≤ c := by rw [← sum_mul]; exact mul_le_of_le_one_left hn v.total

theorem row_bound [NeZero a.n] (ok : Ready a) (hq : Fintype.card F ≤ 2^62)
    (x : Fin a.n → F) (hx : Function.Injective x) (m : Prior (Fin a.k → F)) :
    ∑ r, ∑ y, Z a x r y m.val ≤ ((remCost a).c:ℝ) * Fintype.card (Row F a.n a.d) := by
  have hn : 0 ≤ ((remCost a).c:ℝ) * Fintype.card (Row F a.n a.d) := by
    have hc : 0 ≤ ((remCost a).c:ℝ) := by
      exact_mod_cast (le_trans (zero_le_one' ℚ) ((unital a).trans ok.coefficient))
    positivity
  unfold Z
  refine prior_bound m _ hn ?_
  intro u
  refine prior_bound m _ hn ?_
  intro v
  refine prior_bound m _ hn ?_
  intro w
  simp_rw [mass]
  have t := triple ok hq x hx u v w
  unfold avg at t
  have hr := (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp t
  exact_mod_cast hr

end CST2.V17Row
