import StreamLabels
import DeferredHeader

/-! A stage tag and the frozen arithmetic layout suffice to define each
typed label split, before the first answer. No other draw is required. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Stream
open Compose Wire Wire.Deferred
set_option exponentiation.threshold 2048
set_option maxRecDepth 6600
set_option maxHeartbeats 3100000

variable {B F K : Type} [Field B] [Field K] {k : Bool}

/-- Each key has one first block and n further blocks. -/
def readAt (e : Packing B K k) (l c : Bool) (n : ℕ) (st : Stage) :=
  parse e l c ((n+1)*42) st

def front (e : Packing B K k) (l c : Bool) (n : ℕ) (st : Stage) :=
  view n (readAt e l c n st)

def back (e : Packing B K k) (l c : Bool) (n : ℕ) (st : Stage) :=
  (front e l c n st).trans (Equiv.prodComm _ _)

def kind (e : Packing B K k) (l c : Bool) (n : ℕ) :
    (st : Stage) → Kind B K k l c (Answer n (Label B K k l c st))
  | .anchor => .anchor (front e l c n .anchor)
  | .projection => .projection (front e l c n .projection)
  | .multiplier => .multiplier (back e l c n .multiplier)
  | .head => .head (back e l c n .head)
  | .tail => .tail (back e l c n .tail)
  | .link => .link (back e l c n .link)
  | .first j => .first j (back e l c n (.first j))
  | .last j => .last j (back e l c n (.last j))

theorem kind_tag (e : Packing B K k) (l c : Bool) (n : ℕ) (st : Stage) :
    (kind e l c n st).tag = some st := by cases st <;> rfl

variable {l c : Bool}

def matchesLabel (k : Bool) (s : Sheet B F K l c) :
    (st : Stage) → Label B K k l c st → Prop
  | .anchor, a => s.form.z = a
  | .projection, a => s.sample = a
  | .multiplier, a => s.first.coins = a
  | .head, a => s.draw = a.1 ∧ s.η = a.2
  | .tail, a => s.lateDraw = a
  | .link, a => s.ζ = a.val
  | .first j, a => (s.early j).z = a
  | .last j, a => (s.late j).z = a

theorem kind_exact (e : Packing B K k) (s : Sheet B F K l c) (n : ℕ) (st : Stage)
    (w : Answer n (Label B K k l c st)) :
    Kind.hit s w (kind e l c n st) ↔ matchesLabel k s st (front e l c n st w).1 := by
  cases st <;> rfl

/-- Reading any sufficient prefix of the same rate stream gives exactly
the admission predicate on the parsed stage of this opening. -/
theorem kind_read (e : Packing B K k) (s : Sheet B F K l c) (n : ℕ) (st : Stage)
    (w : Answer n (Label B K k l c st)) {a : Label B K k l c st} {xs ys zs : List Limb}
    (hw : List.ofFn (tape n _ w).1 = xs ++ zs)
    (h : (readAt e l c n st).read xs = some (a,ys)) :
    Kind.hit s w (kind e l c n st) ↔ matchesLabel k s st a := by
  rw [kind_exact, front, read_view _ w h hw]

end RationalSwitch.Stream