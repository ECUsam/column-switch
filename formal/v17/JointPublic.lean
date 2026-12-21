import JointActual
import GeneratedSetup

/-! Split the independent public matrix source from the actual
execution. The complementary coordinates may subsequently be used
in arbitrary correlated tests. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointPublic
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath JointSpace
set_option maxHeartbeats 2500000
set_option maxRecDepth 10500

variable {l : Label} {t : ℕ} {K : Type} [DecidableEq K]
    (owner : Address l t → K) (X B : Type)

def origin (K : Type) (t : ℕ) : Index K t := .inr (.inr none)
abbrev Row := Y owner X B
abbrev More := ∀ j : {j : Index K t // j ≠ origin K t}, Row owner X B j.val
abbrev Noise :=
  ((Cell (group owner) (origin K t) → PadKey.Block) × (Address l t → StreamDraw.Bank Capacity) × B) ×
    More owner X B

def first : Row owner X B (origin K t) ≃
    X × (Cell (group owner) (origin K t) → PadKey.Block) ×
    (Address l t → StreamDraw.Bank Capacity) × B where
  toFun y := (y.2.1,y.1,y.2.2)
  invFun y := (y.2.1,y.1,y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def split : executions (Row owner X B) ≃ X × Noise owner X B :=
  ((Equiv.piSplitAt (origin K t) (Row owner X B)).trans
    (Equiv.prodCongr (first owner X B) (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

theorem coordinate (w : executions (Row owner X B)) :
    (split owner X B w).1 = (actual owner w).1.1.1 := rfl

abbrev enumerate {W E : Type} [Fintype W] [Nonempty X] (e : W ≃ X × E) : Fintype E :=
  Fintype.ofInjective (fun z => e.symm (Classical.arbitrary X,z))
    (fun _ _ h => congrArg Prod.snd (e.symm.injective h))

theorem inhabited {W E : Type} [Nonempty W] (e : W ≃ X × E) : Nonempty E :=
  ⟨(e (Classical.arbitrary W)).2⟩

end CST2.JointPublic
#print axioms CST2.JointPublic.coordinate
#print axioms CST2.JointPublic.inhabited
