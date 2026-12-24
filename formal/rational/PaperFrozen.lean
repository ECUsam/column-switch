import PaperBound
import PaperCharge
import SnapshotCanonical
import StreamTower
import StreamFuel

/-! Frozen fields, row order and canonical leaf decoder. The only input
to the local probability calculation about the head code is its scalar
list theorem. All tables used for extraction are computed from the log.
See Paper.reserve for the independent-stream version charged in Appendix D. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Paper
open Compose Wire Wire.Deferred Snapshot
set_option maxHeartbeats 4800000
set_option maxRecDepth 8200
set_option exponentiation.threshold 2048


open Prefix.Tower Journal.Wire
open scoped RationalSwitch.Prefix.Tower RationalSwitch.Clock.Bank
variable {U O : Type} [DecidableEq U] [Fintype U]
    (u : U) (k l c : Bool) (n : ℕ)
    (a : Addresses (Profile.Small k) (Base k) (Extension k) (Address U) l c)

abbrev labels (i : Address U) :=
  Stream.Pad (Profile.Small k) (Extension k) k l c n (a.route i)

abbrev Values := Clock.Bank.Public (labels k l c n a)

variable (t : ℚ)
    (q : Clock.Plan (Values k l c n a)
      (Batch (Profile.Small k) (Base k) (Extension k) (Address U) O l c))
    (iv : Digest) (query : Address U → Merkle.Input)
    (roots : Address U → Bool → Option Digest)
    (D : Fin (headLen l) → CST2.Tensor.Word Bool 14 → Base k)
    (lists : CST2.ListBound (Base k) D (Head.T l) (Head.L l))
    (φ : Extension k ≃+* Extension k) (s : Base k)
    (basis : Fin 6 → Extension k)
    (packing : (Fin 6 → Profile.Small k) ≃ Extension k)
    (α : Fin (Numeric.points c) → Profile.Small k) (inj : Function.Injective α)

def run :=
  let ch := Clock.Bank.channels u (labels k l c n a)
  let m := Profile.machine l c (Clock.Bank.supplement u (labels k l c n a))
    (Clock.physical ch t q (Clock.start _)) q.current t iv query roots
  let d := Profile.code k l D lists φ (algebraMap (Base k) (Extension k) s)
  source ch t q (transcript m (Stream.frozenPacking k packing) n a ch.vis
    (canonicalCodec k s α inj) d (canonicalLayout basis))

/-- No decoder correctness, slot stability, book correspondence, receipt
law, conditional independence, or charge bound is a hypothesis. -/
theorem theorem51 (lo : 1 ≤ t) (hi : t ≤ 2^128) :
    (∑ x, flag (run u k l c n a t q iv query roots D lists φ s basis packing α inj x).Bad) /
        Fintype.card (Prefix.World × Tape (Values k l c n a)) <
      522 / 1000 * t / 2^128 := by
  let ch := Clock.Bank.channels u (labels k l c n a)
  let m := Profile.machine l c (Clock.Bank.supplement u (labels k l c n a))
    (Clock.physical ch t q (Clock.start _)) q.current t iv query roots
  exact finite (Stream.frozenPacking k packing) n a ch t q m (canonicalCodec k s α inj)
    (Profile.code k l D lists φ (algebraMap (Base k) (Extension k) s))
    (canonicalLayout basis) lo hi (Profile.small_size k) rfl

end RationalSwitch.Paper
