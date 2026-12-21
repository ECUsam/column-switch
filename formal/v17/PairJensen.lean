import PairCondition

/-! Integral-power form of Jensen and the conditional square step.
All arithmetic is rational, with no need to choose algebraic roots. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PairJensen
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

variable {Ω S : Type} [Fintype Ω] [Fintype S]

def mean (f : Ω → ℚ) := (∑ x, f x) / (Fintype.card Ω:ℚ)

theorem nonneg {f : Ω → ℚ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem mono {f g : Ω → ℚ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_pair (g : Ω × S → ℚ) :
    mean g = mean (fun x => mean (fun s => g (x,s))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  rw [← sum_div]
  ring

variable [Nonempty Ω]

theorem square (g : Ω → ℚ) : (mean g)^2 ≤ mean (fun x => (g x)^2) := by
  have hp : 0 < (Fintype.card Ω:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : (∑ x, g x) = mean g * (Fintype.card Ω:ℚ) := (div_mul_cancel₀ _ hp.ne').symm
  have h := sum_nonneg (s:=univ) (fun x _ => sq_nonneg (g x - mean g))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    nsmul_eq_mul,card_univ] at h
  rw [hd] at h
  change _ ≤ (∑ x, (g x)^2) / (Fintype.card Ω:ℚ)
  apply (le_div_iff₀ hp).mpr
  linarith

theorem dyadic (i : ℕ) (g : Ω → ℚ) :
    (mean g)^(2^i) ≤ mean (fun x => (g x)^(2^i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [pow_succ 2 i,pow_mul]
    by_cases hi : i = 0
    · subst i
      simpa using square g
    · have h0 : 0 ≤ mean g ^ (2^i) := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        rw [pow_succ 2 j,pow_mul]
        exact sq_nonneg _
      exact (pow_le_pow_left₀ h0 ih 2).trans (square _)

/-- Compare the two means using a single positive summand whose
ratio is at least the ratio of the means. No division by f occurs. -/
theorem homogeneous {f g : Ω → ℚ} {u v : ℚ} {k : ℕ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hv : 0 ≤ v)
    (h : ∀ x, u * g x ^ k ≤ v * f x ^ k) :
    u * mean g ^ k ≤ v * mean f ^ k := by
  by_cases hz : ∀ x, g x = 0
  · have e : mean g = 0 := by simp [mean,hz]
    by_cases hk : k = 0
    · simpa [hk] using h (Classical.arbitrary Ω)
    · rw [e,zero_pow hk,mul_zero]
      exact mul_nonneg hv (pow_nonneg (nonneg hf) _)
  push Not at hz
  obtain ⟨a,ha⟩ := hz
  have hc : ∃ x, 0 < g x ∧ f x * mean g ≤ g x * mean f := by
    by_contra hn
    have he (x : Ω) (hx : 0 < g x) : g x * mean f < f x * mean g :=
      lt_of_not_ge fun h => hn ⟨x,hx,h⟩
    have hh : ∑ x, g x * mean f < ∑ x, f x * mean g := by
      refine sum_lt_sum ?_ ⟨a,mem_univ _,he a (lt_of_le_of_ne (hg a) (Ne.symm ha))⟩
      intro x _
      rcases (hg x).eq_or_lt with h0 | hp
      · rw [← h0,zero_mul]
        exact mul_nonneg (hf x) (nonneg hg)
      exact (he x hp).le
    rw [← sum_mul,← sum_mul,mean,mean] at hh
    exact (ne_of_lt hh) (by ring)
  obtain ⟨x,hx,he⟩ := hc
  apply le_of_mul_le_mul_left _ (pow_pos hx k)
  calc
    _ = (u * g x ^ k) * mean g ^ k := by ring
    _ ≤ (v * f x ^ k) * mean g ^ k :=
      mul_le_mul_of_nonneg_right (h x) (pow_nonneg (nonneg hg) _)
    _ = v * (f x * mean g)^k := by rw [mul_pow,mul_assoc]
    _ ≤ v * (g x * mean f)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (hf x) (nonneg hg)) he _) hv
    _ = _ := by rw [mul_pow]; ring

end CST2.PairJensen
#print axioms CST2.PairJensen.nonneg
#print axioms CST2.PairJensen.mono
#print axioms CST2.PairJensen.avg_pair
#print axioms CST2.PairJensen.square
#print axioms CST2.PairJensen.dyadic
#print axioms CST2.PairJensen.homogeneous
