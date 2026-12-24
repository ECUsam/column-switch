import WireRun
import WireOrder
import JournalWire

/-! Six concrete obligations of the bounded, typed experiment. The two
interpreter conditions in RationalSwitch.Wire.Corresponds identify the
physical call order and decoded openings on nonstopped runs. The theorem
still takes a scalar list bound, a tape equivalence and a first-use decoder.
The byte-level implementation must establish these identifications separately. -/
noncomputable section
open Finset
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C H R Z : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype B] [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)
  {A : I → Type} [DecidableEq I] [Fintype I]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Z]
  (spec : Journal.Layout A) (p : Joint.Program A H R) (halt : R) (t : ℚ)
  (view : Tape A ≃ Z × Prefix.Coins)
  (policy : Z → Prefix.Policy I (Book B F K I O C l c))
  (m : Merkle.Machine spec (Journal.stopped spec t halt p))
  (decode : Decoder A B F K k l c)

/-- Both history laws use the same cutoff. The parser sees the same
ordered calls as the log and the policy is common to the two worlds. -/
theorem execution (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (hb : (Fintype.card B : ℚ) = prime k) (hc : m.compact = c)
    (h : Corresponds d e spec (Journal.stopped spec t halt p) view policy m decode) :
    Execution k l c
      (experiment d e spec (Journal.stopped spec t halt p) view policy m)
      (real d e policy) t m.parser := by
  have ht : 0 ≤ t := le_trans zero_le_one lo
  have hv := Journal.stopped_valid spec t halt p ht
  refine ⟨hv, ?_, ?_, Journal.stopped_gates spec t halt p ht, ?_, ?_⟩
  · exact fun w _ => checks d e (booksAt view policy m.stop w) (m.stop w)
  · exact m.parses (experiment d e spec (Journal.stopped spec t halt p) view policy m)
      c hc (fun _ => rfl) (fun _ _ => Iff.rfl)
  · exact reads d e spec _ (booksAt view policy m.stop) m.stop decode hb
      (logged d e spec _ view policy m decode h)
  · exact (common d e spec _ view policy m decode h).replay hv hi

variable [Nonempty Z]

/-- Theorem 5.1 in the finite typed model, specialized to the frozen
row order. The algebra, first-use laws and replay are conclusions. -/
theorem theorem51 (basis : Fin 6 → K) (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (hb : (Fintype.card B : ℚ) = prime k) (hc : m.compact = c)
    (h : Corresponds d (canonicalLayout basis) spec (Journal.stopped spec t halt p)
      view policy m decode) :
    (∑ x, flag (real d (canonicalLayout basis) policy x).Bad) / Fintype.card (Prefix.World × Z)
      < 522 / 1000 * t / 2^128 :=
  extraction lo hi
    (execution d (canonicalLayout basis) spec p halt t view policy m decode lo hi hb hc h)

end RationalSwitch.Wire

namespace RationalSwitch.Wire.Profile
open Compose Numeric Prefix Prefix.Tower
variable {O C H R Z : Type} [Fintype Z] [Nonempty Z]
open scoped RationalSwitch.Prefix.Tower

abbrev Small (k : Bool) := ZMod (modulus k)

theorem small_size (k : Bool) : (Fintype.card (Small k) : ℚ) = prime k := by
  change (Fintype.card (ZMod (modulus k)) : ℚ) = Numeric.prime k
  rw [ZMod.card, Prefix.modulus_eq]

variable (k l c : Bool)

/-- The list theorem is the scalar, full-code input to the projection. -/
def code (D : Fin (headLen l) → CST2.Tensor.Word Bool 14 → Base k)
    (lists : CST2.ListBound (Base k) D (Head.T l) (Head.L l))
    (φ : Extension k ≃+* Extension k) (ξ : Extension k) :
    HeadCode (Base k) (Extension k) k l :=
  ⟨D, lists, base_size k, extension_size k, φ, ξ⟩

variable {U : Type} [DecidableEq U] [Fintype U]
  (aux : Journal.Wire.Address U → Type)
  [∀ i, Fintype (aux i)] [∀ i, Nonempty (aux i)]
  (program : Joint.Program (Journal.Wire.Cell aux) H R)
  (reject : R) (budget : ℚ)
  (iv : Digest) (query : Journal.Wire.Address U → Merkle.Input)
  (roots : Journal.Wire.Address U → Bool → Option Digest)

def machine : Merkle.Machine (Journal.Wire.layout aux)
    (Journal.stopped (Journal.Wire.layout aux) budget reject program) :=
  ⟨c, l, iv, query, roots⟩

variable (split : Tape (Journal.Wire.Cell aux) ≃ Z × Prefix.Coins)
  (strategy : Z → Prefix.Policy (Journal.Wire.Address U)
    (Book (Small k) (Base k) (Extension k) (Journal.Wire.Address U) O C l c))
  (decoder : Decoder (Journal.Wire.Cell aux) (Small k) (Base k) (Extension k) k l c)

/-- The same checked parameter rows cover both fields and both table
choices. Neither the cardinalities nor either parser flag is supplied. -/
theorem bound (D : Fin (headLen l) → CST2.Tensor.Word Bool 14 → Base k)
    (lists : CST2.ListBound (Base k) D (Head.T l) (Head.L l))
    (φ : Extension k ≃+* Extension k) (ξ : Extension k) (basis : Fin 6 → Extension k)
    (lo : 1 ≤ budget) (hi : budget ≤ 2^128)
    (h : Corresponds (code k l D lists φ ξ) (canonicalLayout basis) (Journal.Wire.layout aux)
      (Journal.stopped (Journal.Wire.layout aux) budget reject program) split strategy
      (machine l c aux program reject budget iv query roots) decoder) :
    (∑ x, flag (real (code k l D lists φ ξ) (canonicalLayout basis) strategy x).Bad) /
      Fintype.card (Prefix.World × Z) < 522 / 1000 * budget / 2^128 :=
  RationalSwitch.Wire.theorem51 (code k l D lists φ ξ) (Journal.Wire.layout aux) program reject budget split
    strategy (machine l c aux program reject budget iv query roots) decoder basis lo hi
    (small_size k) rfl h

end RationalSwitch.Wire.Profile
