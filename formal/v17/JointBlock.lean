import GateTape

/-! Read the first 32 bytes of a 168-byte rate block as a
little-endian digest. Its remaining 136 bytes are kept verbatim. -/
open scoped Classical
noncomputable section
namespace CST2.JointBlock
open FramedKey GateReceipt PadKey
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500

abbrev First := Fin 32 → FramedKey.Byte
abbrev Rest := Fin 136 → FramedKey.Byte

def bytes (d : Digest) : First := fun i => (le 32 d.val)[i.val]?.getD 0

theorem as_list (d : Digest) : List.ofFn (bytes d) = le 32 d.val := by
  apply List.ext_getElem
  · rw [List.length_ofFn,le_length]
  · intro i _ hi
    simp only [List.getElem_ofFn,bytes,List.getElem?_eq_getElem hi,Option.getD_some]

theorem bytes_inj : Function.Injective bytes := by
  intro d d' e
  have h := congrArg List.ofFn e
  rw [as_list,as_list] at h
  exact Fin.ext (le_inj (n:=32) d.isLt d'.isLt h)

def word : First ≃ Digest :=
  (Equiv.ofBijective bytes ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨bytes_inj,by
      unfold First Digest FramedKey.Byte
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
      decide +kernel⟩)).symm

theorem little (a : First) : (word a).val = readLE (List.ofFn a) := by
  have e : bytes (word a) = a := word.symm_apply_apply a
  have h := as_list (word a)
  rw [e] at h
  rw [h,read_le _ _ (word a).isLt]

def split : Block ≃ First × Rest where
  toFun b := (fun i => b ⟨i.val,by omega⟩, fun j => b ⟨32+j.val,by omega⟩)
  invFun p i := if h : i.val < 32 then p.1 ⟨i.val,h⟩
    else p.2 ⟨i.val-32,by omega⟩
  left_inv b := by
    funext i
    dsimp only
    split
    · rfl
    · exact congrArg b (Fin.ext (by dsimp; omega))
  right_inv p := by
    apply Prod.ext
    · funext i
      dsimp only
      rw [dite_eq_left i.isLt]
    · funext j
      dsimp only
      rw [dite_eq_right (by omega : ¬32+j.val < 32)]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

def unpack : Block ≃ Digest × Rest :=
  split.trans (Equiv.prodCongr word (Equiv.refl _))

def head (b : Block) : First := fun i => b ⟨i.val,by omega⟩

theorem leading (b : Block) : (unpack b).1.val = readLE (List.ofFn (head b)) :=
  little (head b)

variable {I : Type}
abbrev Residual (i : I) := Rest × (({j : I // j ≠ i} → Block) × Unit)

def place (i : I) : ((I → Block) × Unit) ≃ Digest × Residual i :=
  (((Equiv.prodCongr (Equiv.funSplitAt i Block) (Equiv.refl Unit)).trans
    (Equiv.prodAssoc _ _ _)).trans (Equiv.prodCongr JointBlock.unpack
      (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

variable [Fintype I]

def read (i : I) : ((I → Block) × Unit) ≃ Digest × Fin (Fintype.card (Residual i)) :=
  (place i).trans (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _))

theorem first_bytes (i : I) (x : (I → Block) × Unit) :
    (read i x).1.val = readLE (List.ofFn (head (x.1 i))) := leading (x.1 i)

theorem rest_pos (i : I) : 0 < Fintype.card (Residual i) := Fintype.card_pos

end CST2.JointBlock
#print axioms CST2.JointBlock.as_list
#print axioms CST2.JointBlock.bytes_inj
#print axioms CST2.JointBlock.little
#print axioms CST2.JointBlock.leading
#print axioms CST2.JointBlock.first_bytes
#print axioms CST2.JointBlock.rest_pos
