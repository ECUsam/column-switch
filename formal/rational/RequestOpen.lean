import RequestFrame
import WirePolicy

/-! A caller supplies a decoder of public requests, not facts about
how its calls behave. The verifier looks up the first request, checks
its raw prefix and sampled value, and resolves both work references
against the full visible log. No simulated quantities enter these tests. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
variable {B F K Y : Type} [Field B] [Field K] {k l c : Bool}

def Frame.tag : Frame B F K k l c Y → Option Stage
  | .unused => none
  | @Frame.anchor _ _ _ _ _ _ _ _ _ _ _ .. => some .anchor
  | @Frame.projection _ _ _ _ _ _ _ _ _ _ _ .. => some .projection
  | @Frame.multiplier _ _ _ _ _ _ _ _ _ _ _ .. => some .multiplier
  | @Frame.head _ _ _ _ _ _ _ _ _ _ _ .. => some .head
  | @Frame.tail _ _ _ _ _ _ _ _ _ _ _ .. => some .tail
  | @Frame.link _ _ _ _ _ _ _ _ _ _ _ .. => some .link
  | @Frame.first _ _ _ _ _ _ _ _ _ _ _ j .. => some (.first j)
  | @Frame.last _ _ _ _ _ _ _ _ _ _ _ j .. => some (.last j)

abbrev Requests {I : Type} (V : I → Type) (B F K : Type) [Field B] [Field K] (k l c : Bool) :=
  (i : I) → List (Sigma V) → Frame B F K k l c (V i)

variable {I O C : Type} {A V : I → Type} {spec : Journal.Layout A} [DecidableEq I]
    (v : Visible spec V) (requests : Requests V B F K k l c)

def receipt (xs : List (Sigma V)) (s : Sheet B F K l c) (i : I) (st : Stage) :=
  let frame := requests i (Visible.before i xs)
  ∃ y, Visible.answer i xs = some y ∧ (spec.code i).isKey ∧
    v.permit xs i st ∧ frame.tag = some st ∧ headerOK s y frame

def issued (xs : List (Sigma V)) (b : Book B F K I O C l c) (o : O) :=
  ∀ st, receipt v requests xs (b.opening o) (b.key o st) st

def assemble (xs : List (Sigma V)) (b : Book B F K I O C l c) : Book B F K I O C l c :=
  { b with admitted := fun o => b.admitted o ∧ issued v requests xs b o }

theorem assemble_exact (xs : List (Sigma V)) (b : Book B F K I O C l c) (o : O) :
    (assemble v requests xs b).admitted o ↔ b.admitted o ∧ issued v requests xs b o := Iff.rfl

variable [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Layout K)

/-- Both directions refer to the original arithmetic tests. In particular
an opening with the matching raw requests retains its original result. -/
theorem acceptance (xs : List (Sigma V)) (b : Book B F K I O C l c) (o : O) :
    (output d e (assemble v requests xs b)).accepted o ↔
      (output d e b).accepted o ∧ issued v requests xs b o := by
  change Accept d e (assemble v requests xs b) o ↔ Accept d e b o ∧ _
  constructor
  · intro h
    exact ⟨⟨h.admitRaw.1,h.table,h.anchor,h.checked,h.opened,h.link,h.tail,h.endCheck⟩,
      h.admitRaw.2⟩
  · rintro ⟨h,hw⟩
    exact ⟨⟨h.admitRaw,hw⟩,h.table,h.anchor,h.checked,h.opened,h.link,h.tail,h.endCheck⟩

theorem slot_tag (f : Frame B F K k l c Y) : (slotOf d e f).tag = f.tag := by
  cases f <;> rfl

def tables : Decoder V B F K k l c :=
  fun i xs => slotOf d e (requests i xs)

theorem screened (xs : List (Sigma V)) (b : Book B F K I O C l c) (o : O)
    (h : (assemble v requests xs b).admitted o) :
    (screen d e v (tables requests d e) xs b).admitted o := by
  refine ⟨h.1, ?_⟩
  intro st
  obtain ⟨a,found,key,paid,tag,ok⟩ := h.2 st
  exact ⟨a,found,key,paid,(slot_tag d e _).trans tag,checked_header d e _ _ _ ok⟩

end RationalSwitch.Wire

