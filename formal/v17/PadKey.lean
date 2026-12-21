import FramedKey
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic

/-! Reversal puts the final padded block first. Within a block the byte
order is the usual forward order. The single-byte delimiter case is
0x1f XOR 0x80 = 0x9f. No assumption about the last payload byte is used. -/
namespace CST2.PadKey
open FramedKey

abbrev Block := Fin 168 → FramedKey.Byte

/-- Byte order reversed, with the final rate byte first. -/
def revPad (xs : List FramedKey.Byte) : List FramedKey.Byte :=
  if xs.length % 168 = 167 then 159 :: xs.reverse
  else 128 :: (List.replicate (166 - xs.length%168) 0 ++ 31 :: xs.reverse)

theorem length_pad (xs : List FramedKey.Byte) :
    (revPad xs).length = 168 * (xs.length/168 + 1) := by
  unfold revPad
  split <;> simp only [List.length_cons,List.length_append,List.length_replicate,
    List.length_reverse] <;> omega

theorem pad_inj : Function.Injective revPad := by
  intro xs ys h
  unfold revPad at h
  split at h <;> split at h
  · exact List.reverse_injective (List.cons.inj h).2
  · exact False.elim ((by decide : (159:FramedKey.Byte) ≠ 128) (List.cons.inj h).1)
  · exact False.elim ((by decide : (128:FramedKey.Byte) ≠ 159) (List.cons.inj h).1)
  · have hv := zeros (by decide : (31:FramedKey.Byte) ≠ 0)
      (by decide : (31:FramedKey.Byte) ≠ 0) xs.reverse ys.reverse _ _ (List.cons.inj h).2
    exact List.reverse_injective (List.cons.inj hv.2).2

def pack (xs : List FramedKey.Byte) : Block := fun i => xs[i.rev.val]?.getD 0
def unpack (b : Block) : List FramedKey.Byte := List.ofFn (fun i => b i.rev)

theorem unpack_pack (xs : List FramedKey.Byte) (h : xs.length = 168) :
    unpack (pack xs) = xs := by
  apply List.ext_getElem
  · simp only [unpack,List.length_ofFn,h]
  · intro i _ hi
    simp only [unpack,List.getElem_ofFn,pack,Fin.rev_rev,List.getElem?_eq_getElem hi,
      Option.getD_some]

def blocks : ℕ → List FramedKey.Byte → List Block
  | 0, _ => []
  | n+1, xs => pack (xs.take 168) :: blocks n (xs.drop 168)

theorem unblocks (n : ℕ) (xs : List FramedKey.Byte) (hl : xs.length = 168*n) :
    (blocks n xs).flatMap unpack = xs := by
  induction n generalizing xs with
  | zero =>
    have h : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [blocks,h]
  | succ n ih =>
    have ht : (xs.take 168).length = 168 := by rw [List.length_take]; omega
    have hd : (xs.drop 168).length = 168*n := by rw [List.length_drop]; omega
    rw [blocks,List.flatMap_cons, unpack_pack _ ht, ih _ hd, List.take_append_drop]

def padded (l : Label) (k : Key) : List Block :=
  let xs := encode l k
  blocks (xs.length / 168 + 1) (revPad xs)

theorem padded_inj (l : Label) : Function.Injective (padded l) := by
  intro x y h
  have he := congrArg (List.flatMap unpack) h
  unfold padded at he
  dsimp only at he
  rw [unblocks _ _ (length_pad _),unblocks _ _ (length_pad _)] at he
  exact encode_inj l (pad_inj he)

theorem final_nonzero (l : Label) (k : Key) :
    ∃ a xs, a ≠ 0 ∧ padded l k = a :: xs := by
  unfold padded
  dsimp only
  rw [blocks]
  refine ⟨_,_,?_,rfl⟩
  intro h
  have h₀ := congrFun h (167 : Fin 168)
  change ((revPad (encode l k)).take 168)[0]?.getD 0 = 0 at h₀
  unfold revPad at h₀
  split at h₀
  · exact (by decide : (159:FramedKey.Byte) ≠ 0) h₀
  · exact (by decide : (128:FramedKey.Byte) ≠ 0) h₀

def reversePath (l : Label) (x : Key × ℕ) : List Block :=
  List.replicate x.2 0 ++ padded l x.1

theorem reversePath_inj (l : Label) : Function.Injective (reversePath l) :=
  squeeze_inj (padded l) (final_nonzero l) (padded_inj l)

end CST2.PadKey
#print axioms CST2.PadKey.length_pad
#print axioms CST2.PadKey.pad_inj
#print axioms CST2.PadKey.unpack_pack
#print axioms CST2.PadKey.unblocks
#print axioms CST2.PadKey.padded_inj
#print axioms CST2.PadKey.final_nonzero
#print axioms CST2.PadKey.reversePath_inj
