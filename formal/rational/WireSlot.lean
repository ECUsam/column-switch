import WireChecks
import PrefixField
import JournalFibre

/-! First-use decoding. A slot is chosen before reading its own answer.
The residual coordinate of a bijective label need not be used. A sheet
may depend on every answer, including all subsequent queries. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

variable {Y : Type}
abbrev Point (k : Bool) (K : Type) [Field K] := Prefix.DegreeSix (Prefix.modulus k) K

inductive Slot (B F K : Type) [Field B] [Field K] (k l c : Bool) (Y : Type) : Type 1
  | unused
  | anchor {Z : Type} [Fintype Z] (view : Y ≃ Pair K × Z) (page : Page F l)
  | projection {Z : Type} [Fintype Z] (view : Y ≃ Sample K × Z) (page : Page F l) (a : Form K)
  | multiplier {Z : Type} [Fintype Z] (view : Y ≃ Z × Draws B c) (page : TailPage B c)
  | head {Z : Type} [Fintype Z] (view : Y ≃ Z × Test l × Weight K l) (p : Sheet B F K l c)
  | tail {Z : Type} [Fintype Z] (view : Y ≃ Z × Back c) (p : Second B K c)
  | link {Z : Type} [Fintype Z] (view : Y ≃ Z × Point k K) (p : BeforeLink B K c)
  | first {Z : Type} [Fintype Z] (j : Fin 9) (view : Y ≃ Z × K)
      (q : RoundData K (Rows (Fin 32) (rest 9 (j.val + 1))))
  | last {Z : Type} [Fintype Z] (j : Fin 5) (view : Y ≃ Z × K)
      (q : RoundData K (Rows Unit (rest 5 (j.val + 1))))

def Slot.tag : Slot B F K k l c Y → Option Stage
  | .unused => none
  | @Slot.anchor _ _ _ _ _ _ _ _ _ _ _ .. => some .anchor
  | @Slot.projection _ _ _ _ _ _ _ _ _ _ _ .. => some .projection
  | @Slot.multiplier _ _ _ _ _ _ _ _ _ _ _ .. => some .multiplier
  | @Slot.head _ _ _ _ _ _ _ _ _ _ _ .. => some .head
  | @Slot.tail _ _ _ _ _ _ _ _ _ _ _ .. => some .tail
  | @Slot.link _ _ _ _ _ _ _ _ _ _ _ .. => some .link
  | @Slot.first _ _ _ _ _ _ _ _ _ _ _ j .. => some (.first j)
  | @Slot.last _ _ _ _ _ _ _ _ _ _ _ j .. => some (.last j)

def agree (s : Sheet B F K l c) (y : Y) : Slot B F K k l c Y → Prop
  | .unused => False
  | @Slot.anchor _ _ _ _ _ _ _ _ _ _ _ v p => s.page = p ∧ s.form.z = (v y).1
  | @Slot.projection _ _ _ _ _ _ _ _ _ _ _ v p a => s.page = p ∧ s.form = a ∧ s.sample = (v y).1
  | @Slot.multiplier _ _ _ _ _ _ _ _ _ _ _ v p => s.first.page = p ∧ s.first.coins = (v y).2
  | @Slot.head _ _ _ _ _ _ _ _ _ _ _ v p => s.page = p.page ∧ s.form = p.form ∧ s.sample = p.sample ∧
      s.first = p.first ∧ s.draw = (v y).2.1 ∧ s.η = (v y).2.2
  | @Slot.tail _ _ _ _ _ _ _ _ _ _ _ v p => second e s = p ∧ s.lateDraw = (v y).2
  | @Slot.link _ _ _ _ _ _ _ _ _ _ _ v p => before e s = p ∧ s.ζ = (v y).2.val
  | @Slot.first _ _ _ _ _ _ _ _ _ _ _ j v q => packet (initial d e s) s.early j = q ∧ (s.early j).z = (v y).2
  | @Slot.last _ _ _ _ _ _ _ _ _ _ _ j v q => packet (finalState d e s) s.late j = q ∧ (s.late j).z = (v y).2

variable (books : Y → Book B F K I O C l c) (i : I) (slot : Slot B F K k l c Y)

def BoundAt := ∀ y o st, (books y).key o st = i → Accept d e (books y) o →
    slot.tag = some st ∧ agree d e ((books y).opening o) y slot

variable (stop : Y → I → Prop)
def runs (y : Y) := trace d e (books y) (stop y)

theorem fixedAt (bound : BoundAt d e books i slot) {st : Stage} (hs : slot.tag = some st) :
    fixed (runs d e books stop) i st := by
  intro a o j key ht
  exact Option.some.inj ((bound a o j key ht).1.symm.trans hs)

omit [Field F] [Fintype F] in
theorem size_page (p : Page F l) : Fintype.card p.present ≤ Head.n l := by
  rw [Fintype.card_coe]
  exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact le_rfl)

include d in
theorem q_size : (Fintype.card K : ℚ) = (prime k)^6 := by
  rw [Prefix.tower_size d.card d.tower, Nat.cast_pow, Prefix.modulus_eq]

end RationalSwitch.Wire

