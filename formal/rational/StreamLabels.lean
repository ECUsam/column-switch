import StreamRate
import RequestFrame
import WireOrder

/-! Concrete stage parsers for the independent finite strings of Appendix C.
All retries within a stage share a cursor. At an n+1 block horizon any
particular loop can make at most 42(n+1) completed nonempty attempts. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Stream
open Compose Numeric Wire CST2.Tensor
set_option exponentiation.threshold 2048
set_option maxRecDepth 5400
set_option maxHeartbeats 2200000

def low (m d : ℕ) (h : 2^32 = d*m) : Parser Limb (Fin m) :=
  Parser.one (((finCongr h).trans finProdFinEquiv.symm).trans (Equiv.prodComm _ _))

theorem low_read (m d : ℕ) (h : 2^32 = d*m) (w : Limb) (ws : List Limb) :
    (low m d h).read (w :: ws) =
      some (⟨w.val % m,Nat.mod_lt _ (by
        have hz : d*m ≠ 0 := by rw [← h]; decide
        exact Nat.pos_of_ne_zero fun z => hz (by rw [z,mul_zero]))⟩,ws) := by
  rfl

def smaller {m p : ℕ} (h : p ≤ m) : {i : Fin m // i.val < p} ≃ Fin p where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans_le h⟩,i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def limb (k : Bool) (fuel : ℕ) : Parser Limb (Fin (Prefix.modulus k)) :=
  ((low (2^31) 2 (by decide)).retry (fun i => i.val < Prefix.modulus k) fuel).map
    (smaller (by cases k <;> decide))

def headIndex (l : Bool) (fuel : ℕ) : Parser Limb (Fin (headLen l)) :=
  ((low (2^17) (2^15) (by decide)).retry (fun i => i.val < headLen l) fuel).map
    (smaller (by cases l <;> decide))

def tailIndex (c : Bool) : Parser Limb (Fin (points c)) :=
  low (points c) (if c then 2^17 else 2^18) (by cases c <;> decide)

variable {B K : Type} [Field B] [Field K] {k : Bool}

/-- The tower packing is an explicit input, shared with the arithmetic
instantiation. The rows of the projection use the frozen high-bit order. -/
structure Packing (B K : Type) (k : Bool) where
  residue : Fin (Prefix.modulus k) ≃ B
  tower : (Fin 6 → B) ≃ K

def Packing.base (e : Packing B K k) (fuel : ℕ) : Parser Limb B :=
  (limb k fuel).map e.residue

def Packing.ext (e : Packing B K k) (fuel : ℕ) : Parser Limb K :=
  ((e.base fuel).many 6).map e.tower

def anchorWord (p : Parser Limb K) : (n : ℕ) → Parser Limb (Word K n)
  | 0 => Parser.unit _
  | n + 1 => p.pair (anchorWord p n)

def anchors (p : Parser Limb K) : Parser Limb (Pair K) :=
  let a := (anchorWord p 5).pair (anchorWord p 14)
  a.pair a

def project (p : Parser Limb K) : Parser Limb (Sample K) :=
  ((p.many (2^5)).map (Equiv.arrowCongr (binary 5) (Equiv.refl K))).pair (p.many 4)

/-- The transcript reads ξ then δ at each index j. The typed first
response takes (δ,ξ), each of which is an entire vector. -/
def unzip (r : ℕ) (B : Type) : (Fin r → B × B) ≃ Good.Draw B r where
  toFun w := (fun i => (w i).2, fun i => (w i).1)
  invFun u i := (u.2 i,u.1 i)
  left_inv _ := rfl
  right_inv _ := rfl

def powers (p : Parser Limb B) (c : Bool) : Parser Limb (Draws B c) :=
  ((p.pair p).many (degree c + 1)).map (unzip _ _)

def Label (B K : Type) [Field K] (k l c : Bool) : Stage → Type
  | .anchor => Pair K
  | .projection => Sample K
  | .multiplier => Draws B c
  | .head => Test l × Weight K l
  | .tail => Back c
  | .link => Point k K
  | .first _ | .last _ => K

def parse (e : Packing B K k) (l c : Bool) (fuel : ℕ) :
    (st : Stage) → Parser Limb (Label B K k l c st)
  | .anchor => anchors (e.ext fuel)
  | .projection => project (e.ext fuel)
  | .multiplier => powers (e.base fuel) c
  | .head => ((headIndex l fuel).many (headDraws l)).pair ((e.ext fuel).many (headDraws l))
  | .tail => (tailIndex c).many (tailDraws c)
  | .link => (e.ext fuel).retry
      (fun x => x^(Prefix.modulus k ^ 2) ≠ x ∧ x^(Prefix.modulus k ^ 3) ≠ x) fuel
  | .first _ | .last _ => e.ext fuel

end RationalSwitch.Stream