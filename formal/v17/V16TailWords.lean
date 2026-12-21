import V16TailTransfer
import V16Tail
import HybridLocalSetup

/-! The indexed setup loop in duel/cs/src/code.rs uses index(n), then
base() = (limb(), limb()) for each successive tap. Each rejected limb
consumes a new word. A row stops independently after 126 words. -/
open scoped Classical
noncomputable section
namespace CST2.V16TailWords
open ProductAverage LimbSampling LimbWords LimbProduct V16Tail
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

abbrev Word := Fin (2^32)
abbrev Stream := Fin 126 → Word
abbrev Block (n : ℕ) := Fin n → Stream

variable {F : Type} [Fintype F] {p b n d : ℕ}

def columns : (Fin d → Fin n × F) ≃ Row F n d where
  toFun r := (fun i => (r i).1,fun i => (r i).2)
  invFun r i := (r.1 i,r.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def limb (hp : p = 2013265921 ∨ p = 2130706433) : Rule Word p :=
  masked (show 31 ≤ 32 by decide) (HybridLocalSetup.rejection p hp).1
    (HybridLocalSetup.rejection p hp).2.1

theorem low31 (hp : p = 2013265921 ∨ p = 2130706433) (u : Word) :
    (limb hp).read u =
    if h : u.val % 2^31 < p then some ⟨u.val % 2^31,h⟩ else none := rfl

theorem index (hb : b ≤ 32) (u : Word) :
    ((dyadic hb).read u).map Fin.val = some (u.val % 2^b) := rfl

variable (hp : p = 2013265921 ∨ p = 2130706433) (hb : b ≤ 32)
  (e : Fin p × Fin p ≃ F)

def schedule (d : ℕ) : Schedule Word (Row F (2^b) d) :=
  let l := one (limb hp)
  let base := reindex (pair l l) e
  reindex (batch (pair (one (dyadic hb)) base) d) columns

def read (d : ℕ) (u : Stream) : Option (Row F (2^b) d) :=
  run 126 (program (schedule hp hb e d)) u

def complete (u : Block (2^b)) (t : Tape F (2^b) d) : Prop :=
  ∀ i, read hp hb e d (u i) = some (t i)

/-- Joint domination on the full table, including all unqueried rows.
It does not renormalize the law on the event of success. -/
theorem transfer (A : Tape F (2^b) d → Prop) :
    prob (fun u => ∃ t, complete hp hb e u t ∧ A t) ≤ prob A :=
  V16TailTransfer.completed_table (read hp hb e d)
    (V16TailTransfer.atom (schedule hp hb e d) 126) A

theorem scalar [Field F] (a : Fin (2^b) → F) (ha : Function.Injective a)
    (k d Z : ℕ) :
    prob (fun u => ∃ t : Tape F (2^b) d, complete hp hb e u t ∧
      ¬ CodeRank.scalarZeros (matrix k a t) Z) ≤ rate (Fintype.card F) k (2^b) d Z :=
  (transfer hp hb e _).trans (V16Tail.scalar a ha k d Z)

end CST2.V16TailWords
