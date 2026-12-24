import SnapshotPublic
import StreamRoute

/-! The decoded experiment. An address fixes its domain tag, the public
fields of a template and the names of earlier protocol keys. No label
of a predecessor appears in this interface. A terminal batch contains
only proposed packets with sampled columns, never extraction tables. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Paper
open Compose Wire Wire.Deferred Snapshot
set_option maxHeartbeats 4800000
set_option maxRecDepth 8200
set_option exponentiation.threshold 2048

variable {B F K I O : Type} [Field B] [Field F] [Field K] {k l c : Bool}

structure Addresses (B F K I : Type) [Field B] [Field K] (l c : Bool) where
  route : I → Option Stage
  decode : I → Packet B F K l c
  parent : I → Stage → I
  anchorKey : Digest → I
  coeff : Rounds K 9 → K → Fin 96 → K[X]

structure Batch (B F K I O : Type) [Field B] [Field K] (l c : Bool) where
  packets : O → Packet B F K l c
  key : O → Stage → I
  z : Digest → Pair K
  completed : O → Prop

variable {A : I → Type} [DecidableEq I]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {H R : Type} {spec : Journal.Layout A} {p : Joint.Program A H R}
  (m : Merkle.Machine spec p) (pack : Stream.Packing B K k) (n : ℕ)
  (a : Addresses B F K I l c)
  (v : Visible spec (Stream.Answers B K k l c n a.route))
  (codec : Codec B F c)
  (b : Batch B F K I O l c)

variable (xs : List (Sigma (Stream.Answers B K k l c n a.route))) (o : O)

/-- All messages, including the two coefficients at the current round,
are checked by value. Only the sampled columns are sent. Only completed
word reads are allowed. Permit checks both receipt references in the log. -/
def Parsed : Prop :=
  let r := b.packets o
  b.completed o ∧ b.key o .anchor = a.anchorKey r.commitment.1 ∧
  r.L = a.coeff r.early r.ζ ∧
  ∀ st, let i := b.key o st
    a.route i = some st ∧ (spec.code i).isKey ∧ v.permit xs i st ∧
    (∃ y, Visible.answer i xs = some y ∧
      Stream.observed pack n (publicSheet m v codec r xs) (a.route i) y) ∧
    m.roots i false = some r.commitment.1 ∧
    (2 ≤ Deferred.number st → m.roots i true = some r.tailRoot) ∧
    messages r st = messages (a.decode i) st ∧
    (1 ≤ Deferred.number st → r.commitment.2 = (a.decode i).commitment.2) ∧
    ∀ j, Deferred.number j < Deferred.number st → b.key o j = a.parent i j

def format := Stream.format pack n a.route (body m v codec a.decode) a.parent a.coeff

def frozen (w : Tape A) : Book B F K I O (Commit K) l c :=
  let z := book m w codec b.z b.key b.packets
  {z with admitted := fun i => z.admitted i ∧ Parsed m pack n a v codec b (log v p w) i}

omit [∀ i, Fintype (A i)] in
theorem recorded (w : Tape A)
    (h : (frozen m pack n a v codec b w).admitted o) :
    Published v (format m pack n a v codec) (log v p w)
      ((frozen m pack n a v codec b w).opening o) ((frozen m pack n a v codec b w).key o) := by
  obtain ⟨_,_,_,link,reads⟩ := h
  apply Stream.publish pack n a.route (body m v codec a.decode) a.parent a.coeff v _ _ _ link
  intro st
  obtain ⟨tag,key,paid,⟨y,found,obs⟩,hh,ht,msg,_,prev⟩ := reads st
  have mem := ((Visible.found_trace _ _ _ _).mp found).1
  unfold log at obs
  rw [publicSheet_eq] at obs
  exact ⟨tag,key,paid,⟨y,found,obs⟩,
    printed_book m v codec b.z b.key b.packets a.decode o st w mem key hh ht msg,prev⟩

end RationalSwitch.Paper
