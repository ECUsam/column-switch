import LimbSampling
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! Independent one-coordinate exposure with a space of feasible
messages. The potential uses the dimension of the residual subspace.
A surviving witness is chosen before the next coordinate is read. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.V17RankCore
open ProductAverage LimbSampling
set_option maxHeartbeats 2400000

variable {Ω I A V F : Type} [Fintype Ω] [Fintype A] [Nonempty Ω] [Nonempty A]
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

structure Draw (Ω I A : Type) where
  read : Ω → I → A
  swap : I → (A × Ω ≃ A × Ω)
  same : ∀ i a w, read (swap i (a,w)).2 i = a
  other : ∀ i j, j ≠ i → ∀ a w, read (swap i (a,w)).2 j = read w j

omit [Nonempty Ω] in
theorem redraw (s : A × Ω ≃ A × Ω) (e : Ω → Prop) (g : A → Ω → Prop)
    (he : ∀ a w, e (s (a,w)).2 ↔ g a w) :
    prob e = mean fun a => prob (g a) := by
  have h := mean_reindex s (fun v => Filtration.ind e v.2)
  rw [mean_pair,mean_pair] at h
  simp only [mean_const,mean_indicator] at h
  refine h.symm.trans ?_
  congr 1
  funext a
  rw [← mean_indicator]
  congr 1
  funext w
  simp only [Filtration.ind,he]

theorem payout (P : A → Prop) (t u : ℚ) :
    mean (fun a => u * (t + (1-t) * Filtration.ind P a)) =
      u * (t + (1-t) * prob P) := by
  rw [← mean_indicator]
  have hp : (Fintype.card A : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [mean,mean,← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp

variable (D : Draw Ω I A) (K : I → A → Submodule F V) (good : V → Prop)

def feasible (s : Finset I) (W : Submodule F V) (w : Ω) :=
  ∃ m ∈ W, good m ∧ ∀ i ∈ s, m ∈ K i (D.read w i)

omit [Nonempty Ω] [FiniteDimensional F V] in
theorem step {s : Finset I} {i : I} (hi : i ∉ s) (W : Submodule F V) :
    prob (feasible D K good (insert i s) W) =
      mean (fun a => prob (feasible D K good s (W ⊓ K i a))) := by
  apply redraw (D.swap i)
  intro a w
  constructor
  · rintro ⟨m,hm,ok,all⟩
    refine ⟨m,⟨hm,?_⟩,ok,?_⟩
    · have hr := all i (mem_insert_self ..)
      rw [D.same] at hr
      exact hr
    · intro j hj
      rw [← D.other i j (ne_of_mem_of_not_mem hj hi) a w]
      exact all j (mem_insert_of_mem hj)
  · rintro ⟨m,⟨hm,hk⟩,ok,all⟩
    refine ⟨m,hm,ok,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · rw [D.same]; exact hk
    · rw [D.other i j (ne_of_mem_of_not_mem h hi)]
      exact all j h

theorem decrease (W U : Submodule F V) (m : V) (hm : m ∈ W)
    (t : ℚ) (ht : 0 < t) (hu : t ≤ 1) :
    t ^ finrank F W ≤ (t + (1-t) * (if m ∈ U then 1 else 0)) *
      t ^ finrank F (W ⊓ U : Submodule F V) := by
  by_cases h : m ∈ U
  · rw [ite_eq_left h,mul_one,add_sub_cancel,one_mul]
    exact pow_le_pow_of_le_one ht.le hu (Submodule.finrank_mono inf_le_left)
  · have neq : (W ⊓ U : Submodule F V) ≠ W :=
      fun he => h (show m ∈ W ⊓ U from he.symm ▸ hm).2
    have hl := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left neq)
    rw [ite_eq_right h,mul_zero,add_zero,← pow_succ']
    exact pow_le_pow_of_le_one ht.le hu hl

theorem dimension (s : Finset I) (W : Submodule F V) (ρ t : ℚ)
    (hρ : 0 ≤ ρ) (ht : 0 < t) (hu : t ≤ 1)
    (cost : ∀ i m, good m → prob (fun a => m ∈ K i a) ≤ ρ) :
    prob (feasible D K good s W) ≤
      (ρ + (1-ρ)*t)^s.card / t^finrank F W := by
  let p := ρ + (1-ρ)*t
  have ep : p = t + (1-t)*ρ := by unfold p; ring
  have hp : 0 ≤ p := ep.symm ▸ add_nonneg ht.le (mul_nonneg (sub_nonneg.mpr hu) hρ)
  induction s using Finset.induction_on generalizing W with
  | empty =>
    have h1 : prob (feasible D K good ∅ W) ≤ 1 := by
      rw [prob]
      rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),one_mul]
      exact Nat.cast_le.mpr (card_le_univ _)
    rw [card_empty,pow_zero]
    refine h1.trans ?_
    rw [le_div_iff₀ (pow_pos ht _),one_mul]
    exact pow_le_one₀ ht.le hu
  | @insert i s hi ih =>
    by_cases hex : ∃ m ∈ W, good m
    · obtain ⟨m,hm,ok⟩ := hex
      rw [step D K good hi,card_insert_of_notMem hi,pow_succ]
      let u := p^s.card / t^finrank F W
      have hstep (a : A) : prob (feasible D K good s (W ⊓ K i a)) ≤
          u * (t + (1-t) * Filtration.ind (fun a => m ∈ K i a) a) := by
        refine (ih _).trans ?_
        unfold u
        rw [div_mul_eq_mul_div,div_le_div_iff₀ (pow_pos ht _) (pow_pos ht _),mul_assoc]
        exact mul_le_mul_of_nonneg_left (decrease W (K i a) m hm t ht hu)
          (pow_nonneg hp _)
      refine (mean_mono hstep).trans ?_
      rw [payout]
      have hc : t + (1-t)*prob (fun a => m ∈ K i a) ≤ p := by
        rw [ep]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (cost i m ok) (sub_nonneg.mpr hu))
      exact (mul_le_mul_of_nonneg_left hc
        (div_nonneg (pow_nonneg hp _) (pow_pos ht _).le)).trans_eq (div_mul_eq_mul_div ..)
    · have hn : feasible D K good (insert i s) W = (fun _ => False) := by
        funext w
        apply propext
        exact iff_false_intro fun ⟨m,hm,ok,_⟩ => hex ⟨m,hm,ok⟩
      rw [hn]
      exact le_trans (show prob (fun _ : Ω => False) ≤ 0 by simp [prob])
        (div_nonneg (pow_nonneg hp _) (pow_pos ht _).le)

end CST2.V17RankCore
