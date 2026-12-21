import PrefixBudget

/-! Appendix A.4. A common integer-scaled cap suffices for the three
entry estimates. All constants below are checked in the kernel. -/
open Finset
namespace CST2.CertBudget
open Charges

/-- The normalized products are 22, 99/8 and 891/128. -/
theorem scaled (i : ℕ) (hi : i ∈ ({1,2,3} : Finset ℕ)) :
    (6 : ℚ) ≤ (∏ j ∈ Ioc 0 (i+1), δ j) * (2:ℚ)^(129*(i+1)) := by
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> decide +kernel

theorem share (p : ℕ → ℚ) (i : ℕ) (hi : i ∈ ({1,2,3} : Finset ℕ))
    (hp : p i * (2:ℚ)^(129*(i+1)) ≤ 15/8) :
    p i / (∏ j ∈ Ioc 0 (i+1), δ j) ≤ 5/16 := by
  apply (div_le_iff₀ (prod_pos fun j _ => δ_pos j)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos (by decide +kernel : (0 : ℚ) < 2) (129*(i+1)))
  rw [mul_assoc]
  exact hp.trans ((show (15 : ℚ)/8 ≤ 5/16 * 6 by decide +kernel).trans
    (mul_le_mul_of_nonneg_left (scaled i hi) (by decide +kernel)))

/-- A strict initial budget with no extra positivity assumptions on p. -/
theorem total (p : ℕ → ℚ)
    (hp : ∀ i ∈ ({1,2,3} : Finset ℕ), p i * (2:ℚ)^(129*(i+1)) ≤ 15/8) :
    PrefixBudget.initialCost p < 1 := by
  apply lt_of_le_of_lt (sum_le_sum (fun i hi => share p i hi (hp i hi)))
  decide +kernel

end CST2.CertBudget
#print axioms CST2.CertBudget.scaled
#print axioms CST2.CertBudget.share
#print axioms CST2.CertBudget.total
