import BlockMoment
import CodeBounds
import ProductAverage

/-! Iterate the actual paired matrix. At stage zero the matrix already
contains the first layer. The final list conclusion counts arbitrary
centers in the coordinates of this same code, simultaneously. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockChain
open PairJensen PairBounds PairCondition PairMoment PairSlope BlockMoment
set_option maxHeartbeats 2100000
set_option maxRecDepth 6900

variable {Ω F M J : Type} [Fintype Ω] [Field F] [Fintype F] [Fintype J] [AddCommGroup M]
    [Module F M] [Fintype M] {w B : ℚ} (C : Ω → M →ₗ[F] (J → F))

def finalLayer := next (next (next (next (next C))))

section Layer
local instance (priority := 2400) equality (X : Type) : DecidableEq X :=
  fun x y => Classical.propDecidable (x = y)

theorem five [Nonempty Ω] (hw : 1 ≤ w) (hl : Fintype.card J = 4096*2)
    (hm : mean (fun x => total w (C x)) ≤ B) : Bound (finalLayer C) w B 4096 5 := by
  have h₀ := seed C hw hl hm
  have h₁ := step C hw h₀
  have h₂ := step (next C) hw h₁
  have h₃ := step (next (next C)) hw h₂
  have h₄ := step (next (next (next C))) hw h₃
  exact step (next (next (next (next C)))) hw h₄

omit [Fintype F] [Fintype M] [Fintype J] in
theorem uniform (e : Ω → Prop) : ProductAverage.prob e = mean (Filtration.ind e) := by
  simp only [ProductAverage.prob,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,Filtration.ind,mean]

theorem bound [Nonempty Ω] (hw : 1 ≤ w) (hl : Fintype.card J = 4096*2)
    (hm : mean (fun x => total w (C x)) ≤ B)
    (test : ((2:ℚ)^165 * (ratio F * (factor F w ^ 4096)^5 * B))^32 <
      ((Fintype.card F:ℚ)-1) * w^36930) :
    ProductAverage.prob (violates (finalLayer C) 36930) < 1 / (2:ℚ)^165 := by
  rw [uniform]
  exact block (finalLayer C) hw (five C hw hl hm) test

end Layer

omit [Fintype Ω] [Fintype F] in
theorem lists (x : Ω) (hn : Fintype.card J = 262144)
    (h : ¬violates C 36930 x) (y : J → F) :
    (univ.filter fun m : M => 98424 ≤ (univ.filter fun j => C x m j = y j).card).card < 2455 := by
  let hit := fun m : M => univ.filter fun j => C x m j = y j
  refine CodeBounds.block _ hit hn (fun m hm => (mem_filter.mp hm).2) ?_
  intro u _ v _ ne
  by_contra! bad
  apply h
  refine ⟨u-v,sub_ne_zero.mpr ne,le_trans bad (card_le_card ?_)⟩
  intro j hj
  obtain ⟨a,b⟩ := mem_inter.mp hj
  exact mem_filter.mpr ⟨mem_univ _,by
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm⟩

end CST2.BlockChain
#print axioms CST2.BlockChain.five
#print axioms CST2.BlockChain.uniform
#print axioms CST2.BlockChain.bound
#print axioms CST2.BlockChain.lists
