import ClockCorresponds
import ClockErase
import Frozen

/-! The public experiment only samples a permutation and shared labels.
All extra coordinates used in the replay cancel exactly. -/
noncomputable section
open Finset
open scoped Classical
namespace RationalSwitch.Clock
open Compose Wire
set_option maxRecDepth 6800
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 2048

variable {I O C B F K : Type} {A S V : I → Type} {spec : Journal.Layout A}
    [DecidableEq I] [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
    [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)
    (ch : Channels spec S V) (t : ℚ) (requests : Requests V B F K k l c)
    (q : Plan V (Book B F K I O C l c))

open scoped RationalSwitch.Clock.Bank

def publicBook (x : Prefix.World × Tape S) :=
  Prefix.actual x.1 (publicRun ch t x.2 (assemble ch.vis requests) q (start I) [])

def transcript (x : Prefix.World × Tape S) := output d e (publicBook ch t requests q x)

variable [Fintype I] [∀ i, Fintype (S i)]

theorem same_mass :
    (∑ x, flag (real d e (policy ch t requests q) x).Bad) /
        Fintype.card (Prefix.World × Shared S) =
      (∑ x, flag (transcript d e ch t requests q x).Bad) /
        Fintype.card (Prefix.World × Tape S) :=
  erase (I → Prefix.Seed) (fun x => flag (transcript d e ch t requests q x).Bad)

end RationalSwitch.Clock

