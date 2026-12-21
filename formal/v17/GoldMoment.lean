import GoldGap
import CodeJohnson

/-! Use the empirical frequencies of an actual trimmed list.
Concavity of the gate tangent allows the two sides to be averaged
separately before applying the pairwise moment bound. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GoldMoment
open GoldGap CodeJohnson
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

theorem sides (x y v : ℚ) (hv : v ≤ (x+y)/2) (he : 0 ≤ 1-x-y+v) (hv₀ : 0 ≤ v) :
    (tangent x+tangent y)/2 ≤ localScore x y v := by
  apply le_trans _ (gate x y v hv he hv₀)
  unfold tangent
  have h := mul_nonneg (sub_nonneg.mpr numerical.2.1.le) (sq_nonneg (x-y))
  linarith

variable {X I : Type} [DecidableEq I] [Fintype I]

omit [DecidableEq I] in
theorem divided (f : I → ℚ) (c : ℚ) : (∑ i, f i)/c = ∑ i, f i/c := by
  simp only [div_eq_mul_inv,sum_mul]

def fraction (s : Finset X) (hit : X → Finset I) (i : I) := (weight s hit i:ℚ)/M

theorem moments (s : Finset X) (hit : X → Finset I) (hc : s.card = 220000)
    (hh : ∀ x ∈ s, (hit x).card = 99514)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (hit x ∩ hit y).card ≤ 37785) :
    ∑ i, fraction s hit i = n*τ ∧ ∑ i, (fraction s hit i)^2 ≤ n*V := by
  have h₁ := first s hit hh
  have h₂ := second_le s hit hh hp (by decide)
  rw [hc] at h₁ h₂
  constructor
  · simp only [fraction,← divided,← Nat.cast_sum,h₁]
    decide +kernel
  · simp only [fraction,div_pow,← divided,← Nat.cast_pow,← Nat.cast_sum]
    apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) (sq_nonneg M))
    decide +kernel

omit [DecidableEq I] in
theorem average (x : I → ℚ) (hn : Fintype.card I = 262144)
    (h₁ : ∑ i, x i = n*τ) (h₂ : ∑ i, (x i)^2 ≤ n*V) :
    n*low V ≤ ∑ i, tangent (x i) := by
  simp only [tangent,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  rw [h₁,show (Fintype.card I : ℚ) = n by rw [hn]; decide +kernel]
  have hm := mul_le_mul_of_nonpos_left h₂ (sub_nonpos.mpr numerical.2.1.le)
  unfold low
  linarith

theorem lower (s : Finset X) (hit : X → Finset I) (hc : s.card = 220000)
    (hn : Fintype.card I = 262144)
    (hh : ∀ x ∈ s, (hit x).card = 99514)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (hit x ∩ hit y).card ≤ 37785)
    (side : I ≃ I) (score : I → ℚ)
    (hl : ∀ i, ∃ v : ℚ, let x := fraction s hit i
                         let y := fraction s hit (side i)
                         v ≤ (x+y)/2 ∧ 0 ≤ 1-x-y+v ∧ 0 ≤ v ∧ M^3 * localScore x y v ≤ score i) :
    M^3*(n*low V) ≤ ∑ i, score i := by
  obtain ⟨h₁,h₂⟩ := moments s hit hc hh hp
  let t := fun i => tangent (fraction s hit i)
  have h (i : I) : M^3*((t i+t (side i))/2) ≤ score i := by
    obtain ⟨v,hv,he,h₀,hle⟩ := hl i
    exact le_trans (mul_le_mul_of_nonneg_left (sides _ _ v hv he h₀) (by decide +kernel)) hle
  have hs := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [← mul_sum,← divided,sum_add_distrib,Equiv.sum_comp side t] at hs
  rw [show ((∑ i, t i) + ∑ i, t i) / 2 = ∑ i, t i by ring] at hs
  exact le_trans (mul_le_mul_of_nonneg_left (average _ hn h₁ h₂) (by decide +kernel)) hs

end CST2.GoldMoment
#print axioms CST2.GoldMoment.sides
#print axioms CST2.GoldMoment.divided
#print axioms CST2.GoldMoment.moments
#print axioms CST2.GoldMoment.average
#print axioms CST2.GoldMoment.lower
