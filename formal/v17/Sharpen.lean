import Retain

/-!
For the second rank in Appendix A.1 use the smaller terminal bound d
when a restriction takes the growth all the way to zero. This saves
one power of the retention cost, with an explicit maximum at the base.
-/
open Finset
open scoped Classical
namespace CST2.Retain

variable {n Z T d t : ℕ}

def rate (n Z T : ℕ) : ℚ := ((n : ℚ) - Z) / (T - Z : ℚ)

theorem rate_one_le (hZT : Z < T) (hT : T ≤ n) : 1 ≤ rate n Z T :=
  (one_le_div₀ (sub_pos.mpr (Nat.cast_lt.mpr hZT))).mpr
    (sub_le_sub (Nat.cast_le.mpr hT) le_rfl)

theorem rate_eq (hZT : Z < T) (n : ℕ) :
    rate n Z T * T = (n : ℚ) + Z * (rate n Z T - 1) := by
  have hpos : 0 < (T - Z : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hZT)
  have he : rate n Z T * (T - Z : ℚ) = (n : ℚ) - Z := div_mul_cancel₀ _ hpos.ne'
  calc
    _ = rate n Z T * (T - Z : ℚ) + Z * rate n Z T := by ring
    _ = _ := by rw [he]; ring

theorem rate_le (hZT : Z < T) (_hT : T ≤ n) : rate n Z T ≤ n := by
  have h1 : 1 ≤ (T - Z : ℚ) := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast Nat.succ_le_of_lt hZT
  apply (div_le_iff₀ (zero_lt_one.trans_le h1)).mpr
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)

/-- If the growth reaches zero, the last step costs at most c d.
Otherwise the stopping threshold is n+d and at most g-1 factors of c
are incurred outside the larger of these two constants. -/
theorem sharp {P I : Type} [Fintype I] (hit : I → P → Prop)
    (hZT : Z < T) (hT : T ≤ Fintype.card I)
    (hhit : ∀ x, T ≤ (univ.filter fun i => hit i x).card)
    (s : Finset P) (g : Finset P → ℕ) (d : ℕ)
    (hzero : ∀ u ⊆ s, g u = 0 → u.card ≤ d)
    (hhigh : ∀ u ⊆ s, Fintype.card I + d < u.card → 0 < g u → (high hit g u).card ≤ Z) :
    (s.card : ℚ) ≤ max ((Fintype.card I : ℚ) + d) (rate (Fintype.card I) Z T * d) *
      rate (Fintype.card I) Z T ^ (g s - 1) := by
  let c := rate (Fintype.card I) Z T
  let M := max ((Fintype.card I : ℚ) + d) (c * d)
  have hc : 1 ≤ c := rate_one_le hZT hT
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hM : 0 ≤ M := le_trans (mul_nonneg hc0 (Nat.cast_nonneg _)) (le_max_right _ _)
  have hpow (k : ℕ) : M ≤ M * c ^ (k - 1) := le_mul_of_one_le_right hM (one_le_pow₀ hc)
  suffices ∀ k : ℕ, ∀ u ⊆ s, g u = k → (u.card : ℚ) ≤ M * c ^ (k - 1) from
    this _ s (Subset.refl _) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hk
    by_cases hb : u.card ≤ Fintype.card I + d
    · have hsmall : (u.card : ℚ) ≤ (Fintype.card I : ℚ) + d := by exact_mod_cast hb
      exact hsmall.trans ((le_max_left _ _).trans (hpow k))
    have hgu : 0 < g u := Nat.pos_of_ne_zero fun h =>
      hb ((hzero u hu h).trans (Nat.le_add_left _ _))
    obtain ⟨i,hi,hs⟩ := step hit hZT hT hhit g u (hhigh u hu (lt_of_not_ge hb) hgu)
      hc (rate_eq hZT _)
    have hsub : keep hit i u ⊆ s := (filter_subset _ _).trans hu
    by_cases hh : g (keep hit i u) = 0
    · have ht : (keep hit i u).card ≤ d := hzero _ hsub hh
      exact hs.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hc0).trans
        ((le_max_right _ _).trans (hpow k)))
    rw [hk] at hi
    have hexp : g (keep hit i u) - 1 + 1 ≤ k - 1 := by omega
    calc
      _ ≤ c * (keep hit i u).card := hs
      _ ≤ c * (M * c ^ (g (keep hit i u) - 1)) :=
        mul_le_mul_of_nonneg_left (ih _ hi _ hsub rfl) hc0
      _ = M * c ^ (g (keep hit i u) - 1 + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hexp) hM

/-- Recover the stated Appendix A.1 constant for every positive dimension. -/
theorem weaken (hZT : Z < T) (hT : T ≤ n) (hd : 0 < d) :
    max ((n : ℚ) + d) (rate n Z T * d) * rate n Z T ^ t ≤
      ((n : ℚ) + 1) * d * rate n Z T ^ t := by
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans (rate_one_le hZT hT)) _)
  apply max_le
  · rw [add_mul, one_mul]
    exact add_le_add_left (le_mul_of_one_le_right (Nat.cast_nonneg _) hd') _
  · exact mul_le_mul_of_nonneg_right
      ((rate_le hZT hT).trans (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _)

end CST2.Retain
#print axioms CST2.Retain.rate_one_le
#print axioms CST2.Retain.rate_eq
#print axioms CST2.Retain.rate_le
#print axioms CST2.Retain.sharp
#print axioms CST2.Retain.weaken
