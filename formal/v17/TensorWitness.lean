import TensorCover

/-! Each bad outcome has several labelled witnesses. This argument does
not require independence or disjointness of witness events. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TensorWitness
open TensorCover
set_option maxHeartbeats 3000000

variable {Ω I : Type} [Fintype Ω] [Fintype I] {μ : Ω → ℚ}
  {k : ℕ} (hμ : ∀ x, 0 ≤ μ x) (bad : Ω → Prop) (test : I → Ω → Prop)

def witnesses (x : Ω) := univ.filter (fun i => test i x)

include hμ in
theorem multiple (found : ∀ x, bad x → k ≤ (witnesses test x).card) :
    (k : ℚ) * mass μ bad ≤ ∑ i, mass μ (test i) := by
  simp only [mass,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  have e : (∑ i, if test i x then μ x else 0) =
      ((witnesses test x).card : ℚ) * μ x := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [e]
  by_cases hb : bad x
  · rw [ite_eq_left hb]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (found x hb)) (hμ x)
  · rw [ite_eq_right hb,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hμ x)

include hμ in
theorem divide (hk : 0 < k) (found : ∀ x, bad x → k ≤ (witnesses test x).card)
    {a : ℚ} (each : ∀ i, mass μ (test i) ≤ a) :
    mass μ bad ≤ (Fintype.card I : ℚ) * a / k := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk),mul_comm]
  refine (multiple hμ bad test found).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => each i

include hμ in
theorem at_support (p : Table) (c : Checked p) (M : ℕ) (hm : M ∈ slots p)
    (hq : 1 < p.q) (found : ∀ x, bad x → p.q-1 ≤ (witnesses test x).card)
    (count : Fintype.card I ≤ p.N.choose M * (p.a*p.q^p.b)^M)
    (each : ∀ i, mass μ (test i) ≤
      (p.ρ : ℚ)*p.ω M*(p.m*M).choose (p.u M)*((p.γ:ℚ)/p.q)^(p.u M)) :
    mass μ bad ≤ term p M := by
  let a := (p.ρ : ℚ)*p.ω M*(p.m*M).choose (p.u M)*((p.γ:ℚ)/p.q)^(p.u M)
  have hn : 0 ≤ a := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  refine (divide hμ bad test (Nat.sub_pos_of_lt hq) found each).trans ?_
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr count) hn)
      (Nat.cast_nonneg _)) ?_
  rw [restore p c M hm]
  apply le_of_eq
  simp only [numerator,Nat.cast_mul,Nat.cast_pow,div_pow,mul_pow,← pow_mul]
  ring

end CST2.TensorWitness
#print axioms CST2.TensorWitness.multiple
#print axioms CST2.TensorWitness.divide
#print axioms CST2.TensorWitness.at_support
