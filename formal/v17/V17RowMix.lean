import V16TailTap
import Mathlib.Tactic.LinearCombination

/-! Translate a simultaneous kernel by two independent coordinate
columns. Counting the translated copies costs no rank enumeration. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Row
open V16Tail ProductAverage
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

variable {F : Type} [Field F] {d : ℕ}

def dots (v y : Fin d → F) := ∑ i, v i * y i

def wide (v w : Fin d → F) := ∃ i j, v i * w j ≠ v j * w i

def flat (v w : Fin d → F) := v = 0 ∧ w = 0

theorem different {v w : Fin d → F} (h : wide v w) : v ≠ 0 := by
  rintro rfl
  obtain ⟨i,j,h⟩ := h
  exact h (by simp)

theorem solve {a b c e u v x y : F}
    (det : a*e ≠ b*c) (hs : a*u+b*v = a*x+b*y) (ht : c*u+e*v = c*x+e*y) :
    u = x ∧ v = y := by
  have hz : a*e-b*c ≠ 0 := sub_ne_zero.mpr det
  exact ⟨mul_left_cancel₀ hz (by linear_combination e*hs - b*ht),
    mul_left_cancel₀ hz (by linear_combination a*ht - c*hs)⟩

variable [Fintype F]

theorem two {v w : Fin d → F} (h : wide v w) :
    prob (fun y => dots v y = 0 ∧ dots w y = 0) * (Fintype.card F:ℚ)^2 ≤ 1 := by
  obtain ⟨i,j,det⟩ := h
  let T := fun y => dots v y = 0 ∧ dots w y = 0
  let A := univ.filter T
  let f : (F × F) × ↥A → (Fin d → F) := fun t k =>
    t.2.val k + ((if k = i then t.1.1 else 0) + (if k = j then t.1.2 else 0))
  have ev (x : Fin d → F) (t : (F × F) × ↥A) (hx : dots x t.2.val = 0) :
      dots x (f t) = x i * t.1.1 + x j * t.1.2 := by
    unfold dots at hx ⊢
    simp only [f,mul_add,sum_add_distrib,hx,zero_add]
    simp
  have hf : Function.Injective f := by
    intro r s he
    have hr := (mem_filter.mp r.2.property).2
    have hs := (mem_filter.mp s.2.property).2
    have eq : r.1 = s.1 := by
      obtain ⟨h₁,h₂⟩ := solve (u:=r.1.1) (v:=r.1.2) (x:=s.1.1) (y:=s.1.2) det
        (by rw [← ev v r hr.1, he, ev v s hs.1]) (by rw [← ev w r hr.2, he, ev w s hs.2])
      exact Prod.ext h₁ h₂
    refine Prod.ext eq (Subtype.ext ?_)
    funext k
    have hk := congrFun he k
    unfold f at hk
    rw [eq] at hk
    exact add_right_cancel hk
  have hc : Fintype.card F ^ 2 * A.card ≤ Fintype.card (Fin d → F) := by
    simpa only [Fintype.card_prod,Fintype.card_coe,pow_two] using Fintype.card_le_of_injective f hf
  unfold prob
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),one_mul,mul_comm]
  exact_mod_cast hc

theorem mono {Ω : Type} [Fintype Ω] (P Q : Ω → Prop) (h : ∀ i, P i → Q i) : prob P ≤ prob Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩)

theorem one {v w : Fin d → F} (h : ¬flat v w) :
    prob (fun y => dots v y = 0 ∧ dots w y = 0) * (Fintype.card F:ℚ) ≤ 1 := by
  have cost (x : Fin d → F) (hx : x ≠ 0) : prob (fun y => dots x y = 0) ≤ 1/(Fintype.card F:ℚ) := by
    have t := Batch28.independent 0 x hx
    have he : (fun a b : Fin d => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin d)) := Subsingleton.elim _ _
    rw [he] at t
    simpa only [dots, zero_add] using t
  refine (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp ?_
  by_cases hv : v = 0
  · simpa only [hv,dots,Pi.zero_apply,zero_mul,sum_const_zero,true_and] using
      cost w (fun hw => h ⟨hv,hw⟩)
  · exact (mono _ _ fun _ hy => hy.1).trans (cost v hv)

end CST2.V17Row
