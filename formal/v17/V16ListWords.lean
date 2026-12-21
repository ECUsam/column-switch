import V16ListCost
import V16RankComplete

/-! Residual list events in the word sampler. A failed table must finish
all its own rows. Charging this event on the full uncensored law avoids
any division by a completion probability. The distance charge and the
timeout charge are separate. -/
open scoped Classical
noncomputable section
namespace CST2.V16ListWords
open ProductAverage V16Lists V16ListCost V16Rank V16Tail V16RankTapes
open V16RankComplete V16TailWords
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

def cost (F : Type) [Field F] [Fintype F] (p : ℕ) [CharP F p] : ℚ :=
  residual one (points F p 2 32768) + residual two (points F p 8 8192)

variable {Ω F : Type} [Fintype Ω] [Field F] [Fintype F] {p : ℕ} [CharP F p]
    (hp : p = 2013265921 ∨ p = 2130706433) (e : Fin p × Fin p ≃ F)
    (b : Blocks Ω)

def exception (w : Ω) : Prop :=
  (∃ a : First F, complete hp (show 15 ≤ 32 by decide) e (b.first w) a ∧
    ¬ tests one (points F p 2 32768) a) ∨
  (∃ v : Second F, complete hp (show 13 ≤ 32 by decide) e (b.second w) v ∧
    ¬ tests two (points F p 8 8192) v)

theorem charge [Nonempty Ω] : prob (exception hp e b) ≤ cost F p := by
  let _ : NeZero one.n := ⟨by decide +kernel⟩
  let _ : NeZero two.n := ⟨by decide +kernel⟩
  have h₁ := V16TailWords.transfer hp (show 15 ≤ 32 by decide) e
    (fun a : First F => ¬ tests one (points F p 2 32768) a)
  have h₂ := V16TailWords.transfer hp (show 13 ≤ 32 by decide) e
    (fun v : Second F => ¬ tests two (points F p 8 8192) v)
  exact V16Rank.combine
    ((b.first_uniform _).trans_le (h₁.trans (leftover one (points F p 2 32768))))
    ((b.second_uniform _).trans_le (h₂.trans (leftover two (points F p 8 8192))))
    (fun _ => id)

theorem recover (K C : Type) [Field K] [Fintype K] [Algebra F K] [Fintype C]
    (hq : Fintype.card F = p^2) {w : Ω} {a : First F} {v : Second F}
    (ha : complete hp (show 15 ≤ 32 by decide) e (b.first w) a)
    (hv : complete hp (show 13 ≤ 32 by decide) e (b.second w) v)
    (hz₁ : CodeRank.scalarZeros (matrix 2048 (points F p 2 32768) a) 2283)
    (hz₂ : CodeRank.scalarZeros (matrix 256 (points F p 8 8192) v) 293)
    (ok : ¬ exception hp e b w) :
    full K C one (points F p 2 32768) a ∧ full K C two (points F p 8 8192) v := by
  have q : Fintype.card F = 2013265921^2 ∨ Fintype.card F = 2130706433^2 := by
    rw [hq]
    rcases hp with rfl|rfl <;> decide +kernel
  exact V16Lists.both K C q
    ⟨hz₁,Classical.byContradiction fun h => ok (.inl ⟨a,ha,h⟩)⟩
    ⟨hz₂,Classical.byContradiction fun h => ok (.inr ⟨v,hv,h⟩)⟩

end CST2.V16ListWords
