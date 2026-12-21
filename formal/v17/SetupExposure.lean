import TensorWitness
import SetupUnion

/-! From local factorial moments and witness multiplicity to one setup
exception. The change of distribution for diagonal seeds concerns
the sum over all messages. No bound for an individual diagonal message
is inferred from the aggregate comparison. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.SetupExposure
open TensorCover TensorMoment
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
def weight (Ω : Type) [Fintype Ω] (_ : Ω) : ℚ := 1 / Fintype.card Ω

omit [Nonempty Ω] in
theorem nz (x : Ω) : 0 ≤ weight Ω x := div_nonneg zero_le_one (Nat.cast_nonneg _)

omit [Nonempty Ω] in
theorem measured (e : Ω → Prop) : mass (weight Ω) e = ProductAverage.prob e := by
  rw [mass,ProductAverage.prob]
  unfold weight
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

theorem norm : ∑ x, weight Ω x = 1 := by
  unfold weight
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_self (Nat.cast_pos.mpr Fintype.card_pos).ne']

variable (p : Table) (M : ℕ) (bad : Ω → Prop)

structure Exposure (p : Table) (M : ℕ) (bad : Ω → Prop) where
  labels : ℕ
  count : labels ≤ p.N.choose M * (p.a * p.q^p.b)^M
  test : Fin labels → Ω → Prop
  scale : ∀ w, bad w → p.q-1 ≤ (TensorWitness.witnesses test w).card
  size : ℕ
  positive : 0 < size
  steps : ℕ
  charge : Fin labels → Fin (p.ω M) → ℕ → Fin size → ℕ
  history : Fin labels → Fin (p.ω M) → ℕ → Setoid (Fin size)
  dimension : Fin labels → Fin (p.ω M) → ℕ → ℕ
  prior : ∀ a i k, k < steps → Known (history a i k) (total (charge a i) k)
  localMoment : ∀ a i k, k < steps → Local (weight (Fin size)) ((p.γ:ℚ) / p.q)
    (history a i k) (charge a i k) (dimension a i k)
  dims : ∀ a i, ∑ k ∈ range steps, dimension a i k = p.m*M
  change : (∑ a, mass (weight Ω) (test a)) ≤ (p.ρ:ℚ) *
    ∑ a, mass (weight (Fin size))
      (fun z => ∃ i, p.u M ≤ total (charge a i) steps z)

omit [Nonempty Ω] in
theorem one (h : Exposure p M bad) (hq : 1 < p.q) (a : Fin h.labels) :
    mass (weight (Fin h.size)) (fun z => ∃ i, p.u M ≤ total (h.charge a i) h.steps z) ≤
      (p.ω M : ℚ) * (((p.m*M).choose (p.u M) : ℚ) * ((p.γ:ℚ)/p.q)^(p.u M)) := by
  let _ : Nonempty (Fin h.size) := ⟨⟨0,h.positive⟩⟩
  have e := TensorOrders.orders (nz (Ω:=Fin h.size)) norm (Nat.cast_nonneg p.γ)
    (Nat.cast_pos.mpr (show 0 < p.q by omega))
    (h.prior a) (h.localMoment a) (h.dims a) (p.u M)
    (fun z => ∃ i, p.u M ≤ total (h.charge a i) h.steps z) (fun _ u => u)
  rwa [Fintype.card_fin] at e

omit [Nonempty Ω] in
theorem at_size (h : Exposure p M bad) (hq : 1 < p.q) (checked : Checked p)
    (hm : M ∈ slots p) : mass (weight Ω) bad ≤ term p M := by
  have hk : (0:ℚ) < ((p.q-1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have top := (TensorWitness.multiple nz bad h.test h.scale).trans h.change
  have s := top.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun a _ => one p M bad h hq a)) (Nat.cast_nonneg p.ρ))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have e := (Nat.cast_le (α:=ℚ)).mpr h.count
  have pos : 0 ≤ (p.ω M : ℚ) * (((p.m*M).choose (p.u M) : ℚ) * ((p.γ:ℚ)/p.q)^(p.u M)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
  apply (mul_le_mul_iff_right₀ hk).mp
  refine (s.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e pos)
    (Nat.cast_nonneg p.ρ))).trans ?_
  rw [restore p checked M hm]
  have hq' : (0 : ℚ) < p.q := Nat.cast_pos.mpr (by omega)
  rw [← mul_div_assoc, mul_div_mul_left _ _ hk.ne']
  apply le_of_eq
  simp only [numerator,Nat.cast_mul,Nat.cast_pow,div_pow,mul_pow,← pow_mul]
  ring

structure Proof (p : Table) (e : Ω → Prop) where
  hq : 1 < p.q
  check : Checked p
  test : ℕ → Ω → Prop
  cover : ∀ w, e w → ∃ i ∈ slots p, test i w
  showAt : ∀ i ∈ slots p, Exposure p i (test i)

omit [Nonempty Ω] in
theorem rate {p : Table} {e : Ω → Prop} (h : Proof p e) :
    ProductAverage.prob e < 1/(2:ℚ)^165 := by
  rw [← measured]
  exact support p h.check nz e h.test h.cover
    (fun i hi => at_size p i _ (h.showAt i hi) h.hq h.check hi)

end CST2.SetupExposure
#print axioms CST2.SetupExposure.nz
#print axioms CST2.SetupExposure.measured
#print axioms CST2.SetupExposure.norm
#print axioms CST2.SetupExposure.one
#print axioms CST2.SetupExposure.at_size
#print axioms CST2.SetupExposure.rate
