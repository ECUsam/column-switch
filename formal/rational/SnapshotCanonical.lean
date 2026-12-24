import SnapshotPage
import WireOrder
import PrefixField

/-! Canonical decoding of the uncompressed leaf payloads in Appendix B.
A leaf's blocks are kept by the log in reverse order. Within each block
Merkle.pair stores the SHA words low-index first, each in big-endian byte
order; prime coordinates on the wire use little-endian 32-bit words. -/
noncomputable section
open Finset CST2.Tensor
open scoped Classical
namespace RationalSwitch.Snapshot
open Merkle Wire Numeric
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def limb (d : Digest) (j : ℕ) : ℕ :=
  let b := d.val / 2^(32*j) % 2^32
  ∑ k ∈ range 4, (b / 256^(3-k) % 256) * 256^k

def unpack (xs : List Block) (j : ℕ) : ℕ :=
  let pair := xs.reverse[j / 16]?.getD (0,0)
  limb (if j % 16 < 8 then pair.1 else pair.2) (j % 8)

def canonical (k : Bool) (n : ℕ) (xs : List Block) : Prop :=
  xs.length = n ∧ ∀ j < 16 * n, unpack xs j < Prefix.modulus k

variable {B F : Type} [Field B] [Field F] {c : Bool}
variable (k : Bool) (s : F) (α : Fin (points c) → B) (inj : Function.Injective α)

def headWords (xs : List Block) : HeadColumn F :=
  fun a => (unpack xs (2 * number 5 a) : F) + s * (unpack xs (2 * number 5 a + 1) : F)

def tailWords (xs : List Block) : TailColumn B := fun j => (unpack xs j.val : B)

def canonicalCodec : Codec B F c where
  head xs := if canonical k 4 xs then some (headWords s xs) else none
  tail xs := if canonical k 6 xs then some (tailWords xs) else none
  points := α
  distinct := inj

theorem canonical_head (xs : List Block) (col : HeadColumn F) :
    (canonicalCodec k s α inj).head xs = some col ↔ canonical k 4 xs ∧ headWords s xs = col := by
  simp only [canonicalCodec]
  split <;> simp_all

theorem canonical_tail (xs : List Block) (col : TailColumn B) :
    (canonicalCodec k s α inj).tail xs = some col ↔ canonical k 6 xs ∧ tailWords xs = col := by
  simp only [canonicalCodec]
  split <;> simp_all

theorem head_row (xs : List Block) (i : Fin 32) :
    headWords s xs (binary 5 i) =
      (unpack xs (2 * i.val) : F) + s * (unpack xs (2 * i.val + 1) : F) := by
  rw [headWords,number_binary]

end RationalSwitch.Snapshot
