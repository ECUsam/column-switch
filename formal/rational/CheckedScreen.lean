import CheckedSlot
import CheckedReceipt

/-! Parse an opening against the public, chronological sequence. The
equivalence below separates the received book's admission flag, its
registration, and the fact that both receipts were actually read. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {B F K : Type} [Field B] [Field K] {k l c : Bool}
variable [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Layout K)

variable {I H R O C : Type} {A V : I → Type} {spec : Journal.Layout A}
   [DecidableEq I] (v : Visible spec V) (dec : Decoder V B F K k l c)

def observeStage (xs : List (Sigma V)) (s : Sheet B F K l c) (i : I) (st : Stage) :=
  let u := dec i (Visible.before i xs)
  ∃ a, Visible.answer i xs = some a ∧ (spec.code i).isKey ∧
    v.permit xs i st ∧ u.tag = some st ∧ agree d e s a u

def screen (xs : List (Sigma V)) (b : Book B F K I O C l c) : Book B F K I O C l c :=
  { b with admitted := fun o => b.admitted o ∧
      ∀ st, observeStage d e v dec xs (b.opening o) (b.key o st) st }

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  (p : Joint.Program A H R) (w : Tape A) (b : Book B F K I O C l c) (o : O)

theorem observe_iff (s : Sheet B F K l c) (i : I) (st : Stage) :
    observeStage d e v dec (Merkle.tracePrefix (fun j => v.read j (w j))
        (Journal.calls p w)) s i st ↔
    (i ∈ Journal.calls p w ∧ (spec.code i).isKey ∧ work spec p w i st ∧
      (atRead p (v.expand dec) w i).tag = some st ∧
      agree d e s (w i) (atRead p (v.expand dec) w i)) ∧
      Visible.references spec (Journal.calls p w) i st := by
  simp only [observeStage, Visible.before_trace, atRead, Visible.found_trace]
  have u := v.decode_trace dec d e s w i (Journal.earlier (Journal.calls p w) i) st
  constructor
  · rintro ⟨a,⟨hi,rfl⟩,key,paid,tag,data⟩
    have h := (v.permit_iff p w i st hi).mp paid
    exact ⟨⟨hi,key,h.1,u.mpr ⟨tag,data⟩⟩,h.2⟩
  · rintro ⟨⟨hi,key,paid,tag,data⟩,refs⟩
    exact ⟨_,⟨hi,rfl⟩,key,(v.permit_iff p w i st hi).mpr ⟨paid,refs⟩,u.mp ⟨tag,data⟩⟩

theorem screen_iff :
    (screen d e v dec (Merkle.tracePrefix (fun i => v.read i (w i))
        (Journal.calls p w)) b).admitted o ↔
      b.admitted o ∧ Registered d e spec p (v.expand dec) w (b.opening o) (b.key o) ∧
        ∀ st, Visible.references spec (Journal.calls p w) (b.key o st) st := by
  simp only [screen, observe_iff, Registered, forall_and]

theorem screen_registered
    (h : (screen d e v dec (Merkle.tracePrefix (fun i => v.read i (w i))
        (Journal.calls p w)) b).admitted o) :
    Registered d e spec p (v.expand dec) w (b.opening o) (b.key o) :=
  ((screen_iff d e v dec p w b o).mp h).2.1

theorem screen_complete (ha : b.admitted o)
    (hr : Registered d e spec p (v.expand dec) w (b.opening o) (b.key o))
    (hh : Visible.consulted spec (Journal.calls p w) (b.key o .head))
    (ht : Visible.consulted spec (Journal.calls p w) (b.key o .tail)) :
    (screen d e v dec (Merkle.tracePrefix (fun i => v.read i (w i))
        (Journal.calls p w)) b).admitted o := by
  refine (screen_iff d e v dec p w b o).mpr ⟨ha,hr,?_⟩
  intro st
  cases st with
  | head => exact hh
  | tail => exact ht
  | _ => trivial

end RationalSwitch.Wire

