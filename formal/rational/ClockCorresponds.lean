import ClockOrder
import RequestOpen
import WireRun

/-! Order and registration are pointwise consequences of a single
source program. The opening lemma does not require an absence of parser
stops. The visible transcript is recovered before any arithmetic test. -/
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

def policy := strategy ch t (assemble ch.vis requests) q
def decoder := ch.vis.expand (tables requests d e)

omit [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K] in
theorem call_order (hi : t ≤ 2^128) (w : Tape A) :
    (play (split ch t q) (policy ch t requests q) w).2 =
      Prefix.freshList spec (journal ch t q) w :=
  order ch t w (assemble ch.vis requests) q hi

omit [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K] in
theorem delivered (hi : t ≤ 2^128) (w : Tape A) :
    (play (split ch t q) (policy ch t requests q) w).1 =
      assemble ch.vis requests (visibleLog ch t w q) ((journal ch t q).run w) :=
  result ch t w (assemble ch.vis requests) q hi

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem opening (hi : t ≤ 2^128) (w : Tape A) (o : O) :
    let b := (play (split ch t q) (policy ch t requests q) w).1
    b.admitted o → Registered d e spec (journal ch t q) (decoder d e ch requests)
      w (b.opening o) (b.key o) := by
  rw [delivered ch t requests q hi w]
  intro _ h
  exact screen_registered d e ch.vis (tables requests d e) (journal ch t q) w
    ((journal ch t q).run w) o (screened ch.vis requests d e _ _ _ h)

theorem corresponds (m : Merkle.Machine spec (journal ch t q)) (hi : t ≤ 2^128) :
    Corresponds d e spec (journal ch t q) (split ch t q) (policy ch t requests q) m
      (decoder d e ch requests) where
  order := call_order ch t requests q hi
  opening w _ o := opening d e ch t requests q hi w o

end RationalSwitch.Clock

