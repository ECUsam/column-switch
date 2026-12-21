import TensorMoment

/-! The witnessing order may depend on the outcome. All order-specific
estimates are unconditional, allowing arbitrary dependence. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TensorOrders
open TensorMoment
set_option maxHeartbeats 2000000

variable {Ω I : Type} [Fintype Ω] [Fintype I] {μ : Ω → ℚ}

theorem cover (hμ : ∀ x, 0 ≤ μ x) (bad : Ω → Prop) (test : I → Ω → Prop)
    (found : ∀ x, bad x → ∃ i, test i x) :
    (∑ x ∈ univ.filter bad, μ x) ≤ ∑ i, ∑ x ∈ univ.filter (test i), μ x := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have hn (i : I) (_ : i ∈ (univ : Finset I)) : 0 ≤ if test i x then μ x else 0 := by
    split
    · exact hμ _
    · exact le_rfl
  by_cases h : bad x
  · obtain ⟨i,hi⟩ := found x h
    rw [ite_eq_left h]
    have one := single_le_sum hn (mem_univ i)
    rw [ite_eq_left hi] at one
    exact one
  · rw [ite_eq_right h]
    exact sum_nonneg hn

variable [Nonempty Ω] {charge : I → ℕ → Ω → ℕ} {history : I → ℕ → Setoid Ω}
  {dim : I → ℕ → ℕ} {n : ℕ}

theorem orders (hμ : ∀ x, 0 ≤ μ x) (norm : ∑ x, μ x = 1)
    {γ q : ℚ} (hg : 0 ≤ γ) (hq : 0 < q)
    (prior : ∀ i k, k < n → Known (history i k) (total (charge i) k))
    (cells : ∀ i k, k < n → Local μ (γ/q) (history i k) (charge i k) (dim i k))
    {m M : ℕ} (dims : ∀ i, ∑ k ∈ range n, dim i k = m*M) (u : ℕ)
    (bad : Ω → Prop) (found : ∀ x, bad x → ∃ i, u ≤ total (charge i) n x) :
    (∑ x ∈ univ.filter bad, μ x) ≤
      (Fintype.card I : ℚ) * (((m*M).choose u : ℚ) * (γ/q)^u) := by
  refine (cover hμ bad (fun i x => u ≤ total (charge i) n x) found).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  refine le_trans (le_of_eq ?_) (paper hμ norm hg hq (prior i) (cells i) (dims i) u)
  apply sum_congr _ fun _ _ => rfl
  ext x
  simp only [mem_filter]

end CST2.TensorOrders
#print axioms CST2.TensorOrders.cover
#print axioms CST2.TensorOrders.orders
