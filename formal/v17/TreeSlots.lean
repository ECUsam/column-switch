import TreeMachine
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set

/-! Split the fixed tree coordinates out of a dependent product. Some i
is the i-th digest draw and none is the auxiliary coordinate of swapAt.
Every other component stays in the same order on the complement. -/
open scoped Classical
noncomputable section
namespace CST2.TreeSlots
open TreeMachine
set_option maxHeartbeats 1800000

variable {J D : Type} {t : ℕ} {Y : J → Type}

abbrev Rest (Y : J → Type) (slot : Option (Fin t) ↪ J) :=
  ∀ j : {j // j ∉ Set.range slot}, Y j.val

variable (slot : Option (Fin t) ↪ J) (read : ∀ i, Y (slot i) ≃ D)

def split : (∀ j, Y j) ≃ ((i : Option (Fin t)) → Y (slot i)) × Rest Y slot :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range slot) Y).trans
    (Equiv.prodCongr
      (Equiv.piCongrLeft (fun j : Set.range slot => Y j.val)
        (Equiv.ofInjective slot slot.injective)).symm (Equiv.refl _))

def iso : (∀ j, Y j) ≃ Tape (Rest Y slot) D t :=
  (split (Y:=Y) slot).trans <|
    (Equiv.prodCongr (Equiv.piCongrRight read) (Equiv.refl _)).trans
      { toFun := fun z => ((z.2,fun i => z.1 (some i)),z.1 none)
        invFun := fun z => (fun i => Option.casesOn i z.2 z.1.2,z.1.1)
        left_inv := by
          intro z
          apply Prod.ext
          · funext i
            cases i <;> rfl
          · rfl
        right_inv := by intro z; rfl }

theorem digest (w : ∀ j, Y j) (i : Fin t) :
    (iso slot read w).1.2 i = read (some i) (w (slot (some i))) := rfl

theorem rest (w : ∀ j, Y j) (j : {j // j ∉ Set.range slot}) :
    (iso slot read w).1.1 j = w j.val := rfl

theorem dummy (w : ∀ j, Y j) :
    (iso slot read w).2 = read none (w (slot none)) := rfl

theorem line {S B : Type} (A : Machine (Rest Y slot) S B D t)
    (w : ∀ j, Y j) (i : Fin (A.m (iso slot read w))) :
    let j : Fin t := ⟨i.val,lt_of_lt_of_le i.isLt (A.cap _)⟩
    (lines A (iso slot read w) i).out = read (some j) (w (slot (some j))) := rfl

end CST2.TreeSlots
#print axioms CST2.TreeSlots.digest
#print axioms CST2.TreeSlots.rest
#print axioms CST2.TreeSlots.dummy
#print axioms CST2.TreeSlots.line
