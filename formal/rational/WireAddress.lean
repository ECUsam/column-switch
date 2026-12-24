import WireSlot
import MerkleCausal

/-! Typed first-use addresses. Decoding can use the queried address and
the ordered prefix of earlier calls, but cannot inspect this reply or
a later answer. All registration and work checks refer to the same log. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

variable {H R : Type} {A : I → Type} [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (spec : Journal.Layout A) (p : Joint.Program A H R)


abbrev Decoder (A : I → Type) (B F K : Type) [Field B] [Field K] (k l c : Bool) :=
  (i : I) → List (Sigma A) → Slot B F K k l c (A i)

variable (decode : Decoder A B F K k l c)
    (books : Tape A → Book B F K I O C l c)

def atRead (w : Tape A) (i : I) := decode i
    (Merkle.tracePrefix w (Journal.earlier (Journal.calls p w) i))

def work (w : Tape A) (i : I) : Stage → Prop
  | .head => Journal.Receipt spec p w i false
  | .tail => Journal.Receipt spec p w i true
  | _ => True

/-- Syntax of a logged opening at one tape. No condition quantifies
over alternatives to the current answer or over failing events. -/
def Registered (w : Tape A) (s : Sheet B F K l c) (keys : Stage → I) :=
  ∀ st, let i := keys st
    i ∈ Journal.calls p w ∧ (spec.code i).isKey ∧ work spec p w i st ∧
      (atRead p decode w i).tag = some st ∧ agree d e s (w i) (atRead p decode w i)

def Logged := ∀ w o, (books w).admitted o →
  Registered d e spec p decode w ((books w).opening o) ((books w).key o)

variable (w : Tape A) (i : I)

omit [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K] in
theorem stable (a : A i) : atRead p decode (Function.update w i a) i = atRead p decode w i :=
  congrArg (decode i) (Merkle.trace_update_before p w i a (Or.inl rfl))

abbrev branch (w : Tape A) (i : I) (y : A i) := Function.update w i y

theorem bind (hl : Logged d e spec p decode books) :
    BoundAt d e (books ∘ branch w i) i (atRead p decode w i) := by
  intro y o st key ac
  have h := hl _ _ ac.admitRaw st
  change (books (Function.update w i y)).key o st = i at key
  dsimp only at h
  rw [key, stable] at h
  simp only [branch, Function.update_self] at h
  exact h.2.2.2

def Active := ∃ (y : A i) (o : O) (st : Stage), (books (branch w i y)).key o st = i ∧
  Accept d e (books (branch w i y)) o

theorem authorize (hl : Logged d e spec p decode books) (active : Active d e books w i) :
    (∀ y, i ∈ (Journal.log spec p (branch w i y)).keys) ∧
    ((atRead p decode w i).tag = some .head →
      ∀ y, (Journal.log spec p (branch w i y)).authorized i false) ∧
    ((atRead p decode w i).tag = some .tail →
      ∀ y, (Journal.log spec p (branch w i y)).authorized i true) := by
  obtain ⟨y,o,st,key,ac⟩ := active
  have h := hl _ _ ac.admitRaw st
  dsimp only at h
  rw [key] at h
  obtain ⟨seen,code,paid,_,_⟩ := h
  have id := (bind d e spec p decode books w i hl y o st key ac).1
  refine ⟨Journal.reached_once spec p ⟨y,mem_filter.mpr
    ⟨List.mem_toFinset.mpr seen,code⟩⟩, ?_, ?_⟩
  · intro hd
    have he := Option.some.inj (id.symm.trans hd)
    subst st
    exact Journal.paid_once spec p ⟨y,paid⟩
  · intro hd
    have he := Option.some.inj (id.symm.trans hd)
    subst st
    exact Journal.paid_once spec p ⟨y,paid⟩

end RationalSwitch.Wire

