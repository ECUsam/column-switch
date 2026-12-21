import PairJensen

/-! The power comparison is the rational homogeneous form of a bound
on the expectation of the dyadic root. Each fresh layer doubles its
denominator. A final indicator test gives the Markov bound. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PairBounds
open PairJensen PairCondition PairMoment PairSlope
set_option maxHeartbeats 170000
set_option maxRecDepth 7400

variable {Ω S : Type} [Fintype Ω] [Fintype S]

def Control (i : ℕ) (Z : Ω → ℚ) (B : ℚ) : Prop :=
  ∀ ⦃u v : ℚ⦄ ⦃k : ℕ⦄ (g : Ω → ℚ), 0 ≤ u → 0 ≤ v → (∀ x, 0 ≤ g x) →
    (∀ x, u * (g x ^ (2^i)) ^ k ≤ v * (Z x) ^ k) →
      u * (mean g ^ (2^i)) ^ k ≤ v * B ^ k

variable [Nonempty Ω] {i : ℕ} {Z : Ω → ℚ} {A B : ℚ}

theorem initial (hz : ∀ x, 0 ≤ Z x) (h : mean Z ≤ B) : Control 0 Z B := by
  intro u v k g _ hv hg h₀
  simp only [pow_zero,pow_one] at h₀ ⊢
  exact (homogeneous hz hg hv h₀).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg hz) h _) hv)

omit [Nonempty Ω] in
theorem lift [Nonempty S] (h : Control i Z B) (ha : 0 ≤ A)
    {U : Ω × S → ℚ} (hn : ∀ x, 0 ≤ U x)
    (step : ∀ x, mean (fun s => U (x,s)) ≤ A * Z x ^ 2) :
    Control (i+1) U (A * B ^ 2) := by
  intro u v k g hu hv hg h₀
  rw [avg_pair,pow_succ 2 i,pow_mul, mul_pow, ← mul_assoc,← pow_mul _ 2 k,← pow_mul _ 2 k]
  refine h (fun x => mean (fun s => g (x,s))) hu (mul_nonneg hv (pow_nonneg ha _))
    (fun x => nonneg fun s => hg (x,s)) ?_
  intro x
  let f (s : S) := g (x,s) ^ (2^(i+1))
  let z (s : S) := U (x,s)
  have hh : u * mean f ^ k ≤ v * mean z ^ k :=
    homogeneous (fun s => hn _) (fun s => pow_nonneg (hg (x,s)) _) hv (fun s => h₀ (x,s))
  have he := pow_le_pow_left₀ (pow_nonneg (nonneg fun s => hg (x,s)) (2^(i+1)))
    (dyadic (i+1) (fun s => g (x,s))) k
  have hhi := (mul_le_mul_of_nonneg_left he hu).trans hh
  have hend := hhi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (nonneg fun s => hn (x,s)) (step x) k) hv)
  rw [pow_succ 2 i,pow_mul,mul_pow, ← mul_assoc,← pow_mul _ 2 k,← pow_mul _ 2 k] at hend
  exact hend

omit [Nonempty Ω] in
theorem markov (h : Control i Z B) (hz : ∀ x, 0 ≤ Z x) (p : Ω → Prop)
    {U : ℚ} (hu : 0 ≤ U) (hit : ∀ x, p x → U ≤ Z x) :
    U * mean (Filtration.ind p) ^ (2^i) ≤ B := by
  have hn (x : Ω) : 0 ≤ Filtration.ind p x := by
    unfold Filtration.ind
    split <;> norm_num
  have he (x : Ω) : U * (Filtration.ind p x ^ (2^i)) ^ 1 ≤ 1 * Z x ^ 1 := by
    by_cases hx : p x
    · simpa [Filtration.ind,hx] using hit x hx
    · simpa [Filtration.ind,hx,pow_ne_zero i (by decide : (2:ℕ) ≠ 0)] using hz x
  simpa using h (Filtration.ind p) hu zero_le_one hn he

variable {F M J : Type} [Field F] [Fintype F] [Fintype J] [AddCommGroup M]
  [Module F M] [Fintype M] {w : ℚ}

def ratio (F : Type) [Fintype F] := ((Fintype.card F:ℚ)+1) / ((Fintype.card F:ℚ)-1)

theorem ratio_one (F : Type) [Field F] [Fintype F] : 1 ≤ ratio F := by
  have h : 1 < (Fintype.card F:ℚ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  rw [ratio,le_div_iff₀ (by linarith : 0 < (Fintype.card F:ℚ)-1)]
  linarith

omit [Fintype F] in
theorem positive (hw : 1 ≤ w) (C : M →ₗ[F] (J → F)) : 0 ≤ total w C :=
  sum_nonneg fun _ _ => weight_pos hw _

omit [Nonempty Ω] in
theorem push (C : Ω → M →ₗ[F] (J → F)) (hw : 1 ≤ w)
    (h : Control i (fun x => total w (C x)) B) :
    Control (i+1) (fun y => total w (PairCondition.next C y))
      (factor F w ^ Fintype.card J * ratio F * B ^ 2) := by
  have hf : 0 ≤ factor F w :=
    add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hw)) (Nat.cast_nonneg _))
  refine lift (S := J → F) (Ω := Ω) (Z := fun x => total w (C x))
    (i := i) (A := factor F w ^ Fintype.card J * ratio F) (B := B)
    (U := fun y => total w (PairCondition.next C y)) h
    (mul_nonneg (pow_nonneg hf _) (zero_le_one.trans (ratio_one F))) ?_ ?_
  · intro y
    exact positive hw (PairCondition.next C y)
  · intro x
    change (∑ s : J → F, total w (layer (C x) s)) / (Fintype.card (J → F):ℚ) ≤ _
    exact recurrence (C x) hw

end CST2.PairBounds
#print axioms CST2.PairBounds.initial
#print axioms CST2.PairBounds.lift
#print axioms CST2.PairBounds.markov
#print axioms CST2.PairBounds.ratio_one
#print axioms CST2.PairBounds.positive
#print axioms CST2.PairBounds.push
