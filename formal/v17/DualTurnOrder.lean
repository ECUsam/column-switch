import Tensor

/-! Indexing convention for the eight transmitted field elements.
The first binary fold combines entries separated by offset four. -/
noncomputable section
namespace CST2.DualTurn
open Tensor

def unpack (i : Fin 8) : Word Bool 3 :=
  match i.val with
  | 0 => (false,false,false,())
  | 1 => (false,false,true,())
  | 2 => (false,true,false,())
  | 3 => (false,true,true,())
  | 4 => (true,false,false,())
  | 5 => (true,false,true,())
  | 6 => (true,true,false,())
  | _ => (true,true,true,())

def pack (w : Word Bool 3) : Fin 8 :=
  match (show Bool × Bool × Bool × Unit from w) with
  | (false,false,false,_) => 0
  | (false,false,true,_) => 1
  | (false,true,false,_) => 2
  | (false,true,true,_) => 3
  | (true,false,false,_) => 4
  | (true,false,true,_) => 5
  | (true,true,false,_) => 6
  | (true,true,true,_) => 7

theorem pack_unpack : ∀ i : Fin 8, pack (unpack i) = i := by decide +kernel

theorem unpack_pack : ∀ w : Word Bool 3, unpack (pack w) = w := by
  change ∀ w : Bool × Bool × Bool × Unit, unpack (pack w) = w
  rintro ⟨b,c,d,⟨⟩⟩
  cases b <;> cases c <;> cases d <;> rfl

def order : Fin 8 ≃ Word Bool 3 where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack

end CST2.DualTurn
