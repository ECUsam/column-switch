import SnapshotVisible
import SnapshotBook
import DeferredHeader

/-! The public part of the per-stage header contains roots and messages.
The verifier reconstructs the two frozen pages using its visible prefix.
Neither liveness nor in-order arrival of any predecessor key is needed. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Snapshot
open Journal Joint Compose Merkle Numeric Wire
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {I H R O B F K : Type} {A V : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} {p : Program A H R}
variable [Field B] [Field F] [Field K] {l c : Bool}
variable (m : Machine spec p) (v : Visible spec V) (codec : Codec B F c)
variable (r : Packet B F K l c) (st : Stage)

def messages :=
  let h := Deferred.number st
  (r.commitment.1,
   if 1 ≤ h then some (r.form.s,r.form.t,r.form.u,r.form.rows,r.form.value) else none,
   if 2 ≤ h then some r.tailRoot else none,
   if 3 ≤ h then some r.reply else none,
   fun j : Fin 9 => if 4+j.val ≤ h then some ((r.early j).a,(r.early j).b) else none,
   if 13 ≤ h then some r.h else none,
   if 14 ≤ h then some r.g else none,
   fun j : Fin 5 => if 15+j.val ≤ h then some ((r.late j).a,(r.late j).b) else none)

variable [∀ i, Nonempty (A i)]

def fromPrefix (xs : List (Sigma V)) :=
  let x := messages r st
  (visibleHead m v codec x.1 l xs, x.2.1, x.2.2.1.map (fun t => visibleTail m v codec t xs),
    x.2.2.2)

theorem printed_eq {w : Tape A} {i : I}
    (head : m.registered w i false r.commitment.1)
    (tail : 2 ≤ Deferred.number st → m.registered w i true r.tailRoot) :
    fromPrefix m v codec r st ((tracePrefix w (earlier (calls p w) i)).map v.project) =
      Deferred.printed (sheet m w codec r) st := by
  unfold fromPrefix messages Deferred.printed
  dsimp only
  rw [visibleHead_eq m v codec _ (Or.inl rfl) head]
  by_cases ht : 2 ≤ Deferred.number st
  · rw [ite_eq_left ht, ite_eq_left ht, Option.map_some,
      visibleTail_eq m v codec _ (Or.inl rfl) (tail ht)]
    rfl
  · rw [ite_eq_right ht, ite_eq_right ht]
    rfl

/-- The decoder supplies only a packet template. Values outside the
address's message prefix play no role in the equality below. -/
def body (decode : I → Packet B F K l c) (i : I) (xs : List (Sigma V)) : Sheet B F K l c :=
  let x := decode i
  { page := visibleHead m v codec x.commitment.1 l xs
    form := x.form
    sample := x.sample
    first := ⟨visibleTail m v codec x.tailRoot xs,x.coins,x.reply⟩
    draw := x.draw
    η := x.η
    early := x.early
    h := x.h
    low := x.low
    ζ := x.ζ
    L := x.L
    g := x.g
    lateDraw := x.lateDraw
    late := x.late }

theorem body_printed (decode : I → Packet B F K l c) (i : I) (xs : List (Sigma V)) :
    Deferred.printed (body m v codec decode i xs) st =
      fromPrefix m v codec (decode i) st xs := by
  by_cases h : 2 ≤ Deferred.number st
  · simp only [Deferred.printed, fromPrefix, messages, body, ite_eq_left h, Option.map_some]
  · simp only [Deferred.printed, fromPrefix, messages, body, ite_eq_right h, Option.map_none]

theorem printed_book (z : Digest → Pair K) (key : O → Stage → I)
    (packets : O → Packet B F K l c) (decode : I → Packet B F K l c) (o : O) (stage : Stage)
    (w : Tape A) (hi : key o stage ∈ calls p w) (hkey : (spec.code (key o stage)).isKey)
    (hh : m.roots (key o stage) false = some (packets o).commitment.1)
    (ht : 2 ≤ Deferred.number stage → m.roots (key o stage) true = some (packets o).tailRoot)
    (hp : messages (packets o) stage = messages (decode (key o stage)) stage) :
    Deferred.printed ((book m w codec z key packets).opening o) stage =
      Deferred.printed (body m v codec decode (key o stage) (Visible.before (key o stage)
        (tracePrefix (fun j => v.read j (w j)) (calls p w)))) stage := by
  rw [Visible.before_trace, ← v.project_trace, body_printed]
  have hr : m.registered w (key o stage) false (packets o).commitment.1 :=
    ⟨hi,Or.inl hkey,hh⟩
  have tr (h : 2 ≤ Deferred.number stage) :
      m.registered w (key o stage) true (packets o).tailRoot := ⟨hi,Or.inl hkey,ht h⟩
  refine (printed_eq m v codec (packets o) stage hr tr).symm.trans ?_
  unfold fromPrefix
  rw [hp]

end RationalSwitch.Snapshot
