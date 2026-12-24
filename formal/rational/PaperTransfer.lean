import PaperFrozen
import PaperReady
import SnapshotPayload

/-! Frozen finite independent-stream experiment following the public
permutation coupling. Additional squeezes get their own paid edge.
The loss includes unavailable offline readouts and the coupling charge. -/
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
    (k l c : Bool) (n : ℕ)
    (a : Addresses (Profile.Small k) (Base k) (Extension k) (Address U) l c)

abbrev extra (i : Address U) := labels k l c n a i × Clock.Bank.High

def direct : Visible (Journal.Wire.layout (extra k l c n a)) (Values k l c n a) where
  rest := fun _ => Unit
  finite := fun _ => inferInstance
  split := fun _ => ⟨fun x => (x,()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  word := fun _ => Prod.fst
  correct := fun _ _ => rfl

variable {H : Type} (t : ℚ)
    (halt : Batch (Profile.Small k) (Base k) (Extension k) (Address U) O l c)
    (pr : Joint.Program (Values k l c n a) H
      (Batch (Profile.Small k) (Base k) (Extension k) (Address U) O l c))
    (iv : Digest) (query : Address U → Merkle.Input)
    (roots : Address U → Bool → Option Digest)
    (D : Fin (headLen l) → CST2.Tensor.Word Bool 14 → Base k)
    (lists : CST2.ListBound (Base k) D (Head.T l) (Head.L l))
    (φ : Extension k ≃+* Extension k) (s : Base k)
    (basis : Fin 6 → Extension k)
    (packing : (Fin 6 → Profile.Small k) ≃ Extension k)
    (α : Fin (Numeric.points c) → Profile.Small k) (inj : Function.Injective α)

theorem transfer (lo : 1 ≤ t) (hi : t ≤ 2^128) :
    let spec := Journal.Wire.layout (extra k l c n a)
    let p := Journal.stopped spec t halt pr
    let m := Profile.machine l c (extra k l c n a) pr halt t iv query roots
    let pack := Stream.frozenPacking k packing
    let v := direct k l c n a
    let codec := canonicalCodec k s α inj
    let d := Profile.code k l D lists φ (algebraMap (Base k) (Extension k) s)
    let e := canonicalLayout basis
    let x := fun w => transcript m pack n a v codec d e (log v p w) (p.run w)
    let y := fun w => trace d e (frozen m pack n a v codec (p.run w) w) (m.stop w)
    (∑ w, (flag ((∃ i, m.stop w i) ∨ (x w).Bad ∨
          ∃ o, (x w).accepted o ∧ ¬ Ready (y w) o) +
          ∑ i, (Journal.log spec p w).permutation (Numeric.correction t) i)) /
        Fintype.card (Tape (Values k l c n a)) < 522 / 1000 * t / 2^128 := by
  exact readyReserve t halt pr
    (Profile.machine l c (extra k l c n a) pr halt t iv query roots)
    (Stream.frozenPacking k packing) n a (direct k l c n a) (canonicalCodec k s α inj)
    (Profile.code k l D lists φ (algebraMap (Base k) (Extension k) s))
    (canonicalLayout basis) lo hi (Profile.small_size k) rfl

end RationalSwitch.Paper
