import V17Budget
import V17Entropy
import V17Line
import V17Instances
import V17RowModel

/-! The six setup probabilities are theorems for the two supported fields.
The two physical matrices need no joint independence assumption. -/
open scoped Classical
noncomputable section
namespace CST2.V17Cost
open V16Lists
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024

variable {F : Type} [Field F] [Fintype F] {p : ℕ}
    (hp : p = 2013265921 ∨ p = 2130706433) (hf : Fintype.card F = p^2)

include hp hf

omit [Field F] in
theorem size : 6 ≤ Fintype.card F ∧ 2^309 < (Fintype.card F)^5 ∧ Fintype.card F ≤ 2^62 := by
  rw [hf]
  rcases hp with rfl | rfl <;> decide +kernel

theorem line : V17Budget.Line F := by
  intro a inst ready six hk hu _ x hx
  have big := size hp hf
  let _ : Nonempty (V17Groups.Groups F a.k) := V17Groups.exists_group hk big.1
  let M := V17Line.model a ready six x hx big.2.2
  have hc : 1 ≤ (lineCost a).c := by norm_num [lineCost, six]
  exact V17Instances.lines a x six M rfl rfl rfl
    (V17Walk.uniform M (NeZero.pos a.n) hu (show 0 < (1:ℕ) by decide +kernel) hc big.2.1)

theorem rem : V17Budget.Rem F := by
  intro a inst ready _ _ _ hm x hx
  have big := size hp hf
  let M := V17Row.model a ready (by have := big.1; omega) big.2.2 x hx
  have hc : 1 ≤ (remCost a).c := by
    apply le_trans _ ready.coefficient
    unfold rowUpper rho
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  exact V17Instances.remainder a x M rfl rfl rfl
    (V17Walk.uniform M (NeZero.pos a.n) hm (show 0 < (2:ℕ) by decide +kernel) hc big.2.1)

variable [CharP F p]

theorem sharp : V16ListWords.cost F p ≤ 33/2^163 :=
  V17Budget.sharp hp (line hp hf) (rem hp hf)

theorem cost : V16ListWords.cost F p ≤ 13/2^160 :=
  (sharp hp hf).trans (by decide +kernel)

end CST2.V17Cost
