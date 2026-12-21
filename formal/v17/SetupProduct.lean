import DenseSetup
import SwiftPack
import ExposureComplete

/-! The setup source can be exactly the cartesian product of the
three matrices. Additional randomness is separated by one bijection.
A successful finite prefix can be extended with independent padding. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.SetupProduct
open TensorSetup ExposureSeed
set_option maxRecDepth 9500
set_option maxHeartbeats 3600000

abbrev Three (A B C : Type) := A × B × C

variable {Ω A B C E : Type}
def first (e : Ω ≃ Three A B C × E) : Ω ≃ A × (B × C) × E :=
  e.trans (Equiv.prodAssoc _ _ _)
def flip : Three A B C ≃ Three B A C where
  toFun w := (w.2.1,w.1,w.2.2)
  invFun w := (w.2.1,w.1,w.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
def second (e : Ω ≃ Three A B C × E) : Ω ≃ B × (A × C) × E :=
  first (e.trans (Equiv.prodCongr flip (Equiv.refl _)))
def third (e : Ω ≃ Three A B C × E) : Ω ≃ C × (A × B) × E :=
  second (e.trans (Equiv.prodCongr
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) (Equiv.refl _)))

abbrev DenseWorld (F : Type) :=
  Three (Seed F 16 64 10) (Seed F 16 256 7) (Seed F 16 512 4)
abbrev SwiftWorld (F : Type) [Field F] :=
  Three (SwiftRows.Seeds F 32 11) (SwiftRows.Seeds F 128 8) (SwiftRows.Seeds F 256 5)

variable {F : Type} [Field F] [Fintype F] [Fintype E] [Nonempty E]

def dense (e : Ω ≃ DenseWorld F × E) : DenseSetup.Seeds Ω F where
  first := (Seed F 16 256 7 × Seed F 16 512 4) × E
  second := (Seed F 16 64 10 × Seed F 16 512 4) × E
  third := (Seed F 16 64 10 × Seed F 16 256 7) × E
  hf := inferInstance
  hs := inferInstance
  ht := inferInstance
  nf := inferInstance
  ns := inferInstance
  nt := inferInstance
  head := first e
  mid := second e
  last := third e

def swift (e : Ω ≃ SwiftWorld F × E) : SwiftPack.Inputs Ω F where
  first := (SwiftRows.Seeds F 128 8 × SwiftRows.Seeds F 256 5) × E
  second := (SwiftRows.Seeds F 32 11 × SwiftRows.Seeds F 256 5) × E
  third := (SwiftRows.Seeds F 32 11 × SwiftRows.Seeds F 128 8) × E
  hf := inferInstance
  hs := inferInstance
  ht := inferInstance
  nf := inferInstance
  ns := inferInstance
  nt := inferInstance
  head := first e
  mid := second e
  last := third e

variable {W G : Type} [Fintype W] [Nonempty W] [Fintype G] [Nonempty G]
omit [Fintype E] [Nonempty E] in
theorem completed (p : LimbProduct.Schedule W G) (n : ℕ)
    (e : Ω ≃ ((Fin n → W) × G) × E) :
    ∃ f : Ω ≃ G × (Fin n → W) × E, ∀ w k (hk : k ≤ n) x,
      LimbSampling.run k (LimbProduct.program p) (LimbCutoff.take hk (e w).1.1) = some x →
      (f w).1 = x := by
  obtain ⟨g,hg⟩ := ExposureComplete.schedule p n
  exact ⟨(e.trans (Equiv.prodCongr g (Equiv.refl E))).trans (Equiv.prodAssoc _ _ _),
    fun w => hg (e w).1.1 (e w).1.2⟩

end CST2.SetupProduct
#print axioms CST2.SetupProduct.completed
