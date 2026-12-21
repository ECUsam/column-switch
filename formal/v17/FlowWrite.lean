import FlowLocal

/-! A writer certifies new item values at insertion time. Since unpack
depends only on the item and the sampled seed, the proof for an old
value survives copying, reordering and deletion of other values. A
value absent from the preceding file must be certified on reinsertion. -/
open scoped Classical
noncomputable section
namespace CST2.FlowWrite
open FlowSupplyLog WorkNumbers PhaseDeskRates TensorProfile GeneratedSetup
open FlowNeedBase
set_option maxHeartbeats 4700000
set_option maxRecDepth 16200

variable {F L H S B U J P A C R : Type} {a b p : ℕ} {u : Family}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]

section Items
variable (d : OpeningFile.Format U A S B R F L C a b p u)

def Fresh (before : List A) (after : U) (Q : Supply J) : Prop :=
  ∀ item ∈ d.items after, item ∉ before → ∀ x v,
    d.unpack item x = some v → FlowNeed.Need Q (HeadRead.read v.input)

theorem fresh_of_subset {before : List A} {after : U} {Q : Supply J}
    (sub : d.items after ⊆ before) : Fresh d before after Q := by
  intro item mem new
  exact (new (sub mem)).elim

theorem carry {z z' : U} {Q Q' : Supply J} (ext : Extends Q Q')
    (prev : Fresh d [] z Q) (new : Fresh d (d.items z) z' Q') : Fresh d [] z' Q' := by
  intro item mem hn x v dec
  by_cases old : item ∈ d.items z
  · exact FlowNeed.mono ext (prev item old hn x v dec)
  · exact new item mem old x v dec

theorem ready {z : U} {Q : Supply J} (all : Fresh d [] z Q) : FlowLocal.Ready d z Q := by
  intro x j v dec _ _
  exact all _ (List.get_mem (d.items z) j) (by simp) x v dec
end Items

variable [DecidableEq J] {Y : J → Type} {r : Profile} (M : FreshOrder.Machine Y H)
    (s : H) (f : H → U) (D : GatePath.Codec P Y) (rates : Rates D r)
    (hr : r ∈ profiles) (parser : Parser H D r)
    (d : OpeningFile.Format U A S B R F L C a b p u)

structure Writer where
  Inv : H → Book Y H → Prop
  initial : Inv s (empty Y H) ∧
    Fresh d [] (f s) (FlowSupply.fromBook D rates hr parser (empty Y H))
  miss : ∀ h L, Inv h L → ∀ k, M.pick h = some k → L k = none →
    ∀ y : Y k, Inv (M.step h k y) (record L k h y) ∧
      Fresh d (d.items (f h)) (f (M.step h k y))
        (FlowSupply.fromBook D rates hr parser (record L k h y))
  hit : ∀ h L, Inv h L → ∀ k, M.pick h = some k → ∀ h₀ y, L k = some (h₀,y) →
    Inv (M.step h k y) L ∧ Fresh d (d.items (f h)) (f (M.step h k y))
      (FlowSupply.fromBook D rates hr parser L)

def rules (writer : Writer M s f D rates hr parser d) :
    FlowLocal.Rules M s f D rates hr parser d where
  Inv h L := writer.Inv h L ∧ Fresh d [] (f h) (FlowSupply.fromBook D rates hr parser L)
  initial := writer.initial
  miss := by
    intro h L ih k pick new y
    obtain ⟨inv,add⟩ := writer.miss h L ih.1 k pick new y
    exact ⟨inv,carry d (FlowSupply.increase D rates hr parser (keeps L k h y)) ih.2 add⟩
  hit := by
    intro h L ih k pick h₀ y entry
    obtain ⟨inv,add⟩ := writer.hit h L ih.1 k pick h₀ y entry
    exact ⟨inv,carry d (FlowNeedBase.refl _) ih.2 add⟩
  finish := fun _ _ ih => ready d ih.2

end CST2.FlowWrite
#print axioms CST2.FlowWrite.fresh_of_subset
#print axioms CST2.FlowWrite.carry
#print axioms CST2.FlowWrite.ready
