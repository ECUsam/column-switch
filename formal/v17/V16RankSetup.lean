import V16RankTapes
import V16Tail
import V16Zero

/-! Specialization to the two public quadratic fields. All finite
length estimates apply to the actual two lifted matrices at once. -/
open scoped Classical
noncomputable section
namespace CST2.V16RankSetup
open ProductAverage V16Rank V16RankTapes
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [Fintype F] (K : Type) [Field K] [Fintype K]
  [Algebra F K] {p : ℕ} [CharP F p] {Ω : Type} [Fintype Ω] [Nonempty Ω]
  (hp : p = 2013265921 ∨ p = 2130706433) (hq : Fintype.card F = p^2)
  (s : Setup Ω F)

include hp hq in
theorem sharp {bad : Ω → Prop} (hb : ∀ w, bad w → ¬ Good K p s w) :
    prob bad ≤ 1/2^255 := by
  have h₁ := V16Tail.scalar (points F p 2 32768) (injective hp rfl) 2048 19 2283
  have h₂ := V16Tail.scalar (points F p 8 8192) (injective hp rfl) 256 15 293
  rw [hq] at h₁ h₂
  obtain ⟨a,b⟩ := V16Zero.sharp hp
  exact (bound K p s (h₁.trans a) (h₂.trans b) hb).trans (by decide +kernel)

include hp hq in
theorem certified {bad : Ω → Prop} (hb : ∀ w, bad w → ¬ Good K p s w) :
    prob bad ≤ 14/2^160 :=
  (sharp K hp hq s hb).trans (by decide +kernel)

end CST2.V16RankSetup
