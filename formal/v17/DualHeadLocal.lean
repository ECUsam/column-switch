import DualHeadArk
import DualHeadHistory

/-! Conditional bounds for the actual four-declaration reader. The
accounting can use distinct keys and different histories for the anchors
and for the projection. The final loss quantifies over every projected
candidate, so the later tail transcript may select one arbitrarily. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualHeadLocal
open DualHead DualHeadHistory DualHeadCount Tensor Filtration
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

/-- The charged events fit their own entries in the original fee table. -/
theorem entries {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    fee budgetA ≤ HybridLocal.anchor p .hybrid ∧
    fee budgetP ≤ HybridLocal.projection p .hybrid ∧
    HybridLocal.anchor p .hybrid ≤ HybridLocal.beta p .hybrid ∧
    HybridLocal.projection p .hybrid ≤ HybridLocal.beta p .hybrid := by
  rcases hp with rfl | rfl <;> decide +kernel

variable {Ω F K N : Type} [Field F] [Field K] [Algebra F K] [Fintype N]

/-- No assumption about correctness appears in the history or draws. -/
def loss (slot : N ↪ Fin 65536) {c : Root F K N 5 14} (a : Opening c) : Prop :=
  a.accept ∧ ∃ u : FinishHead.Candidate F K 14,
    ReverseBatch.valid (a.state slot) c.T u ∧
      ¬ ReverseChain.correct c.W a.read a.answer (a.run u)

variable [Fintype F] [Fintype K] [Fintype Ω] {p : ℕ} [CharP F p]
  {r : Ω → Root F K N 5 14} {o : ∀ y, Opening (r y)}
  {R S : Setoid Ω} {x : Ω} {Y : N → Word Bool 5 → F}
  (hp : p = 2013265921 ∨ p = 2130706433)
  (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
  (e : Fin 16384 ≃ Word Bool 14) (slot : N ↪ Fin 65536)
  (h : Before r o R S x (HybridDKT.matrix F hp e slot) Y)

include h hf hk

theorem key_fees :
    avg R (ind fun y => firstFail (r y)) x ≤ HybridLocal.anchor p .hybrid ∧
    (∀ y, R.r x y → avg S (ind fun t => secondFail (o t)) y ≤
      HybridLocal.projection p .hybrid) ∧
    avg R (ind fun y => (o y).bad (2^40)) x < (7281:ℚ)/(10^9 * 2^128) := by
  have hN := (Fintype.card_le_of_injective _ slot.injective).trans_eq
    (Fintype.card_fin _)
  have hL := DualHeadArk.limit (F:=F) hp e slot
  exact ⟨(anchor h hp hf hk hN hL).trans (entries hp).1,
    fun y hy => (projection h hp hf hk hN hL y hy).trans (entries hp).2.1,
    bound h hp hf hk hN hL⟩

/-- Uniformly valid against a candidate chosen after the draw. We
bound the failure of the actual interpolation program, including its
four vector checks, two scalar checks and public raw multilinear value. -/
theorem reader :
    avg R (ind fun y => loss slot (o y)) x < (7281:ℚ)/(10^9 * 2^128) := by
  have hq : 162578044189 < Fintype.card F := by
    rw [hf]
    rcases hp with rfl | rfl <;> decide +kernel
  refine lt_of_le_of_lt ?_ (key_fees hp hf hk e slot h).2.2
  apply avg_mono
  intro y hy
  by_cases he : loss slot (o y)
  · have bad : (o y).bad (2^40) := by
      by_contra ok
      obtain ⟨ha,u,hu,fail⟩ := he
      obtain ⟨hd,_,ht⟩ := h.table y hy
      have hl : ListBound F (r y).D (r y).T 162578044189 := by
        rw [hd,ht]
        exact DualHeadArk.limit hp e slot
      exact fail ((o y).correct slot hl hq ha ok u hu)
    simp only [ind, ite_eq_left he, ite_eq_left bad, le_refl]
  · simp only [ind,ite_eq_right he]
    split <;> simp

end CST2.DualHeadLocal
