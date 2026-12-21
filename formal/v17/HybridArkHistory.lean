import HybridArkBridge
import HybridHistory

/-! The pre-anchor fiber is fixed before any of the two draws. The first
draw is the pair of anchors. The second draw holds any batching and
projection coefficients. The history between them may be finer than the
partition by the anchors. This fee is for a combined draw. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridArkHistory
open Tensor MotherAnchor MotherTable Coordinates CST2.Bind Filtration
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

variable {F I K C : Type} [Field F] [Fintype F] [Fintype I]
  [Field K] [Algebra F K] [Fintype K] [Fintype C]
  {p : ℕ} [CharP F p] {Ω : Type} [Fintype Ω]
  {R S : Setoid Ω} {x : Ω} {a : Ω → Pair K 5 14} {b : Ω → Head.Draw K C 5}

theorem conditional (hp : p = 2013265921 ∨ p = 2130706433)
    (e : Fin 16384 ≃ Word Bool 14) (slot : I ↪ Fin 65536)
    (hf : Fintype.card F = p^2) (hk : Fintype.card K = Fintype.card F ^ 3)
    (Y : I → Word Bool 5 → F)
    (q₀ : Pair K 5 14 → Claim F K 5 14)
    (claims : Pair K 5 14 → C → Claim F K 5 14)
    (i j : Pair K 5 14 → C)
    (val val' : Pair K 5 14 → Word Bool 5 → K)
    (hi : ∀ z, claims z (i z) = query F (chi 14 z.1.2) (val z))
    (hj : ∀ z, claims z (j z) = query F (chi 14 z.2.2) (val' z))
    (h : HybridHistory.Draw R S x a b)
    (bad : Ω → Prop)
    (cover : ∀ y, R.r x y → bad y →
      (a y,b y) ∈ jointBad (Valid K (HybridDKT.matrix F hp e slot) Y 30920 (2^40))
        (fun z => sampleFailures (HybridDKT.matrix F hp e slot) Y 30920
          (q₀ z) (claims z))) :
    avg R (ind bad) x < (7281:ℚ) / (10^9 * 2^128) ∧
    avg R (ind bad) x ≤ HybridLocal.beta p .hybrid := by
  have hb := (HybridArkBridge.certified_tight hp e slot hf hk Y q₀ claims i j
    val val' hi hj).2
  have hq := HybridHistory.scaled h bad _ cover (by decide +kernel : 0 < 10^9 * 2^128) hb
  have hr : avg R (ind bad) x < (7281:ℚ) / (10^9 * 2^128) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq
  exact ⟨hr, hr.le.trans (HybridHistory.room hp)⟩

end CST2.HybridArkHistory
#print axioms CST2.HybridArkHistory.conditional
