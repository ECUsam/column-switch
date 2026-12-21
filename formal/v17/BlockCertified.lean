import BlockDistribution
import BlockTest
import BlockInteger

/-! Appendix D. The explicit six-layer Block head over each Bear
quadratic extension. The only inputs are its field, characteristic
and cardinality. The integer tests are closed kernel calculations. -/
noncomputable section
namespace CST2.BlockCertified
open BlockDistribution
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 8000000

theorem convertTest (q : ℕ) (h : BlockInteger.test q) : BlockTest.passes q := by
  unfold BlockTest.passes BlockTest.comparison BlockTest.Wn
  unfold BlockInteger.test BlockInteger.Wn at h
  exact h

theorem check (F : Type) [Field F] [Fintype F] (q : ℕ)
    (card : Fintype.card F = q) (hp : 1 < q) (h : BlockInteger.test q) :
    BlockDistribution.test F BlockTest.W :=
  BlockTest.test F q card hp (convertTest q h)

theorem baby (F : Type) [Field F] [Fintype F] [CharP F 2013265921]
    (card : Fintype.card F = 2013265921^2) :
    risk (BlockVandermonde.seed F 2013265921 31) < 1 / (2:ℚ)^165 :=
  BlockDistribution.subgroup F 2013265921 31 (CodeBear.baby_root F)
    BlockTest.weight (check F (2013265921^2) card (by decide +kernel) BlockInteger.baby)

theorem koala (F : Type) [Field F] [Fintype F] [CharP F 2130706433]
    (card : Fintype.card F = 2130706433^2) :
    risk (BlockVandermonde.seed F 2130706433 3) < 1 / (2:ℚ)^165 :=
  BlockDistribution.subgroup F 2130706433 3 (CodeBear.koala_root F)
    BlockTest.weight (check F (2130706433^2) card (by decide +kernel) BlockInteger.koala)

end CST2.BlockCertified
#print axioms CST2.BlockCertified.convertTest
#print axioms CST2.BlockCertified.check
#print axioms CST2.BlockCertified.baby
#print axioms CST2.BlockCertified.koala
