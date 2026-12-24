import MerkleTypes
import JournalBase

/-! The deterministic compression parser. The raw wire is a 64-byte string.
The split into framed words uses little-endian address fields and big-endian
digest words, with the first state word occupying the low 32 bits for masks.
We keep the complete nonfinal leaf payload and the unique preceding
continuation. Cached requests do not allocate a second address. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle
open Joint Compose

abbrev Bytes := Fin 64 → Fin 256

def octet (b : Bytes) (i : ℕ) : ℕ := if h : i < 64 then (b ⟨i,h⟩).val else 0

def wordLE (b : Bytes) (i len : ℕ) := ∑ j ∈ range len, octet b (i+j) * 256^j

def wordBE (b : Bytes) (i len : ℕ) := ∑ j ∈ range len, octet b (i+len-1-j) * 256^j

def part (b : Bytes) (i : ℕ) : Digest :=
  ⟨(∑ j ∈ range 8, wordBE b (i+4*j) 4 * 2^(32*j)) % 2^256,
    Nat.mod_lt _ (by decide +kernel)⟩

def pair (b : Bytes) : Block := (part b 0, part b 32)

def zeros (b : Bytes) (i n : ℕ) : Prop := ∀ j, i ≤ j → j < n → octet b j = 0

def size (lite compact tail : Bool) : ℕ :=
  if tail then Numeric.points compact else if lite then 98304 else 131072

def address (lite compact : Bool) (b : Bytes) : Prop :=
  let tail := wordLE b 14 8 = 384
  octet b 0 = 67 ∧ octet b 1 = 83 ∧ octet b 2 = 84 ∧ octet b 3 = 51 ∧
  (wordLE b 14 8 = 384 ∨ wordLE b 14 8 = 256) ∧
  wordLE b 6 8 = size lite compact (decide tail)

/-- Classification at the IV. Different reserved families have different
last two bytes. The command selecting a legal work final is separately
priced by Journal. -/
def atIV (lite compact : Bool) (b : Bytes) : Op :=
  let t := decide (wordLE b 14 8 = 384)
  let k := octet b 4
  let h := octet b 5
  let j := wordLE b 22 8
  if zeros b 40 64 then .link (.work (part b 0) ⟨wordLE b 32 8 % 2^64,
    Nat.mod_lt _ (by decide +kernel)⟩)
  else if address lite compact b then
    if octet b 62 = 128 ∧ octet b 63 = 0 ∧ k = 3 ∧ h = depth compact t + 1 ∧ j = 0
      then .link (.wrapper t (part b 30))
    else if octet b 30 = 128 ∧ zeros b 31 56 ∧ wordBE b 56 8 = 240 ∧ h ≤ depth compact t then
      if k = 2 then .stub ⟨t,h,j⟩
      else if k = (if h = 0 then 0 else 1) ∧ j = 0 then
        .level ⟨t,depth compact t - h⟩
      else .unused
    else .unused
  else .unused

def resume (cursor : Pending) (b : Bytes) : Op :=
  match cursor with
  | .leaf a data =>
    if data.length + 1 = (if a.tail then 6 else 4)
    then .leaf a (pair b :: data) else .link (.leaf a (pair b :: data))
  | .wrapper t d =>
    if zeros b 0 56 ∧ wordBE b 56 8 = 496 then .wrapper t d else .unused
  | .work _ _ =>
    if octet b 0 = 128 ∧ zeros b 1 56 ∧ wordBE b 56 8 = 512 then .work else .unused

structure Input where
  state : Digest
  block : Bytes

variable {I H R : Type} {A : I → Type}

structure Machine (spec : Journal.Layout A) (_p : Joint.Program A H R) where
  compact : Bool
  lite : Bool
  iv : Digest
  query : I → Input
  roots : I → Bool → Option Digest

structure Memory (I : Type) where
  base : Level → Digest
  issued : Level → Prop
  links : Digest → Option Pending
  record : I → Entry
  seen : Finset I

def blank (I : Type) : Memory I where
  base := fun _ => 0
  issued := fun _ => False
  links := fun _ => none
  record := fun _ => ⟨0,.unused,0⟩
  seen := ∅

def Memory.position (s : Memory I) (c : Bool) (d : Digest) (a : Addr) : Prop :=
  let l : Level := ⟨a.tail,depth c a.tail - a.h⟩
  a.h ≤ depth c a.tail ∧ s.issued l ∧ a.idx < 2^l.bits ∧ mask (s.base l) a.idx = d

namespace Machine
variable {spec : Journal.Layout A} {p : Joint.Program A H R} (m : Machine spec p)

def classify (s : Memory I) (x : Input) : Op :=
  if x.state = m.iv then atIV m.lite m.compact x.block
  else if h : ∃ a, s.position m.compact x.state a then
    let a := Classical.choose h
    if a.h = 0 then .link (.leaf a [pair x.block]) else .node a (pair x.block)
  else match s.links x.state with
    | some cursor => resume cursor x.block
    | none => .unused

variable [DecidableEq I]

def push (s : Memory I) (i : I) (a : A i) : Memory I :=
  if i ∈ s.seen ∨ ¬ (spec.code i).isRaw then s else
  let d := (spec.split i a).1
  let o := m.classify s (m.query i)
  let next := {s with
    record := Function.update s.record i ⟨(m.query i).state,o,d⟩
    seen := insert i s.seen}
  match o with
  | .level l => {next with
      base := Function.update s.base l d
      issued := fun e => e = l ∨ s.issued e}
  | .link cursor => {next with links := Function.update s.links d (some cursor)}
  | _ => next

def history (xs : List (Sigma A)) : Memory I :=
  xs.foldl (fun s q => m.push s q.1 q.2) (blank I)

def addresses (xs : List (Sigma A)) := (xs.map Sigma.fst).toFinset

def snapshot (xs : List (Sigma A)) : Snapshot I :=
  let mem := m.history xs
  let js := addresses xs
  let units := js.filter (fun j => (spec.code j).isKey ∨ spec.code j = .external)
  { iv := m.iv
    c := m.compact
    base := mem.base
    issued := mem.issued
    past := js.filter (fun j => (spec.code j).isRaw)
    record := mem.record
    registered := fun b => (units.filter fun j => (m.roots j b).isSome).image
      (fun j => (m.roots j b).getD 0) }

end Machine
end RationalSwitch.Merkle
