import BlockVandermonde
import BlockChain

/-! Block head distribution over all six independent slope vectors.
An event is the existence of a nonzero message with 36930 zeros.
Outside that event every partial-center list has size below 2455. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockDistribution
open PairBounds PairJensen PairCondition PairMoment PairSlope BlockMoment BlockChain
set_option maxHeartbeats 3000000
set_option maxRecDepth 7100

variable {F M J : Type} [Field F] [Fintype F] [Fintype J] [AddCommGroup M]
    [Module F M] [Fintype M] (C : M →ₗ[F] (J → F))

def code := finalLayer (expand C)

section Slope
local instance (priority := 2400) equality (X : Type) : DecidableEq X :=
  fun x y => Classical.propDecidable (x = y)

abbrev Output (J : Type) := ((((((J × Bool) × Bool) × Bool) × Bool) × Bool) × Bool)
def risk : ℚ := ProductAverage.prob (violates (code C) 36930)

def test (F : Type) [Field F] [Fintype F] (w : ℚ) : Prop :=
  ((2:ℚ)^165 * (ratio F * (factor F w ^ 4096)^5 *
    (factor F w ^ 4096 * (Fintype.card F:ℚ)^(2*512) *
      (1+(w^2-1)/(Fintype.card F:ℚ)^2)^4096)))^32 <
    ((Fintype.card F:ℚ)-1)*w^36930

theorem seed_bound {w : ℚ} (hw : 1 ≤ w) (len : Fintype.card J = 4096)
    (h : BlockSeed.Count C 512) (t : test F w) : risk C < 1/(2:ℚ)^165 := by
  have hm := BlockSeed.bound C hw h
  rw [len] at hm
  exact BlockChain.bound (expand C) hw (by rw [Fintype.card_prod,Fintype.card_bool,len]) hm t

theorem compare {Ω : Type} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    ProductAverage.prob P ≤ ProductAverage.prob Q := by
  unfold ProductAverage.prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (card_le_card (fun x hx => mem_filter.mpr
    ⟨mem_univ _,h x (mem_filter.mp hx).2⟩))

theorem sample {w : ℚ} (hw : 1 ≤ w) (len : Fintype.card J = 4096)
    (h : BlockSeed.Count C 512) (t : test F w) :
    ProductAverage.prob (fun x => ∃ y : Output J → F, 2455 ≤
      (univ.filter fun m => 98424 ≤ (univ.filter fun j => code C x m j = y j).card).card)
      < 1/(2:ℚ)^165 := by
  refine lt_of_le_of_lt ?_ (seed_bound C hw len h t)
  unfold risk
  apply compare
  rintro x ⟨y,hy⟩
  by_contra hn
  have length : Fintype.card ((((((J × Bool) × Bool) × Bool) × Bool) × Bool) × Bool) = 262144 := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,len]
  exact (not_lt_of_ge hy) (BlockChain.lists (code C) x length hn y)

end Slope
variable (F : Type) [Field F] [Fintype F]

theorem subgroup (p g : ℕ) (h : IsPrimitiveRoot (CodeBear.omega F p g) (2^18))
    {w : ℚ} (hw : 1 ≤ w) (t : test F w) :
    risk (BlockVandermonde.seed F p g) < 1/(2:ℚ)^165 :=
  seed_bound _ hw (Fintype.card_fin _) (BlockVandermonde.count F p g h) t

end CST2.BlockDistribution
#print axioms CST2.BlockDistribution.seed_bound
#print axioms CST2.BlockDistribution.compare
#print axioms CST2.BlockDistribution.sample
#print axioms CST2.BlockDistribution.subgroup
