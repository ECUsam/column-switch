import WireRun
import WireOrder
import JournalWire

/-! Six concrete obligations of the bounded, typed experiment. The two
remaining interpreter obligations are stated in WireRun.Corresponds:
physical call order and the decoding of admitted openings on nonstopped
runs. There is no premise about the probability of an event. -/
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
  · exact m.parses _ c hc (fun _ => rfl) (fun _ _ => Iff.rfl)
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
