import KeyWords
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set

/-! Separate any injective selection of stream blocks from the complete
tape without discarding the complement. Flatten the selected blocks in
their supplied order and retain the original addresses on the complement. -/
open scoped Classical
noncomputable section
namespace CST2.JointSelect
open FramedKey StreamFramed
set_option maxHeartbeats 2700000
set_option maxRecDepth 6700

variable {I W : Type} {n m : ℕ}

section Tape
variable (addr : Fin n ↪ I) (e : PadKey.Block ≃ (Fin m → W))

def iso : (I → PadKey.Block) ≃
    (Fin (n*m) → W) × ({i : I // i ∉ Set.range addr} → PadKey.Block) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range addr) (fun _ => PadKey.Block)).trans
    (Equiv.prodCongr
      ((Equiv.piCongrLeft (fun _ : Set.range addr => PadKey.Block)
        (Equiv.ofInjective addr addr.injective)).symm.trans (LimbRate.flatten n e))
      (Equiv.refl _))

theorem lookup (w : I → PadKey.Block) (i : Fin n) (b : Fin m) :
    (iso addr e w).1 (finProdFinEquiv (i,b)) = e (w (addr i)) b :=
  LimbRate.in_order e (fun j => w (addr j)) i b

theorem rest (w : I → PadKey.Block) (j : {i : I // i ∉ Set.range addr}) :
    (iso addr e w).2 j = w j.val := rfl

end Tape

variable (l : Label) (t : ℕ) (k : Key)

def addr : Fin (KeyWords.size l t k) ↪ Address l t where
  toFun := KeyWords.addr k
  inj' := fun _ _ h => Fin.ext (congrArg (fun a : Address l t => a.val.2) h)

def first (h : n ≤ KeyWords.size l t k) : Fin n ↪ Address l t where
  toFun i := addr l t k (Fin.castLE h i)
  inj' := fun _ _ he => Fin.ext (congrArg (fun a : Address l t => a.val.2) he)

theorem addr_range (a : Address l t) :
    a ∈ Set.range (addr l t k) ↔ a.val.1 = k := by
  constructor
  · rintro ⟨i,rfl⟩
    rfl
  · intro hk
    have fit : a.val.2 < KeyWords.size l t k := by
      rw [← hk]
      exact (KeyWords.fits l t _ _).mp a.property
    exact ⟨⟨a.val.2,fit⟩,Subtype.ext (Prod.ext hk.symm rfl)⟩

theorem first_range (h : n ≤ KeyWords.size l t k) (a : Address l t) :
    a ∈ Set.range (first l t k h) ↔ a.val.1 = k ∧ a.val.2 < n := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨rfl,i.isLt⟩
  · rintro ⟨hk,hi⟩
    exact ⟨⟨a.val.2,hi⟩,Subtype.ext (Prod.ext hk.symm rfl)⟩

theorem key_lookup (e : PadKey.Block ≃ (Fin m → W)) (w : Address l t → PadKey.Block)
    (i : Fin (KeyWords.size l t k)) (b : Fin m) :
    (iso (addr l t k) e w).1 (finProdFinEquiv (i,b)) = e (w (KeyWords.addr k i)) b :=
  lookup _ e w i b

theorem first_lookup (h : n ≤ KeyWords.size l t k) (e : PadKey.Block ≃ (Fin m → W))
    (w : Address l t → PadKey.Block) (i : Fin n) (b : Fin m) :
    (iso (first l t k h) e w).1 (finProdFinEquiv (i,b)) =
      e (w (KeyWords.addr k (Fin.castLE h i))) b :=
  lookup _ e w i b

end CST2.JointSelect
#print axioms CST2.JointSelect.lookup
#print axioms CST2.JointSelect.rest
#print axioms CST2.JointSelect.addr_range
#print axioms CST2.JointSelect.first_range
#print axioms CST2.JointSelect.key_lookup
#print axioms CST2.JointSelect.first_lookup
