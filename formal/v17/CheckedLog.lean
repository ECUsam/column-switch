import FixedProfile
import LedgerView
import PhaseHook
import RawRead

/-! A terminal record contains the ordered tree log, all completed
receipts and the data used to interpret the openings. The event is
computed from those receipts. No agreement between two Boolean reports
is a parameter. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.CheckedLog
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView PathOpening
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200

variable {J S B H P V I F K C U : Type} [DecidableEq J] {Y : J → Type}
  {t a b : ℕ} {r : Profile} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype C]
  {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}

structure End (S B U : Type) where
  context : U
  count : ℕ
  entries : Fin count → TreeFreeze.Entry S B digest

structure Reader (U I S B V F K C : Type) [Field F] [Field K] [Algebra F K]
    [Fintype K] [Fintype C] (a b : ℕ) where
  transcript : U → I → Transcript F K C a b
  complete : U → I → Prop
  decode : S → List Bool → B → Option V
  requests : U → I → S → digest → List Bool → B → V → Prop

variable (A : Ledger M s D r t S B) (R : Reader U I S B V F K C a b)
  (context : executions Y → U)

def finish (w : executions Y) : End S B U :=
  ⟨context w,_,lines A w⟩

def failed (child : B → Bool → digest) (z : End S B U) : Bool := decide (
  ∃ i, R.complete z.context i ∧
    (∀ j d p u v, R.requests z.context i j d p u v →
      TreeFreeze.Path z.entries child z.count (j,[]) d p u ∧ R.decode j p u = some v) ∧
    (opening (R.transcript z.context i)).accept ∧ ¬success (R.transcript z.context i))

abbrev data := R.transcript ∘ context
def doneAt (skip : executions Y → Prop) (w : executions Y) (i : I) :=
  ¬skip w ∧ R.complete (context w) i
abbrev asks := R.requests ∘ context

variable [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [Fintype J] [DecidableEq S]
  (skip : executions Y → Prop) (desk : PhaseKeys.Desk D r)
  (script : PhaseHook.Schedule M s D desk (data R context) (doneAt R context skip) t)

def receipts := PhaseHook.routing M s D desk (data R context) (doneAt R context skip) script

variable {oracle : OnlineLoss.Exec Bool t 0}
    (h : PermCells.Nodes xorRate (failed R A.child ∘ finish A context)
      (fun w => (A.graph w).card) A.graph ∅ oracle univ)

def realize := LedgerView.assemble A
  (PhaseHook.parsed M s D desk (data R context) (doneAt R context skip) script) h

omit [DecidableEq S] in
theorem detected (w : executions Y) (ok : ¬skip w) :
    (realize A R context skip desk script h).flag w = true ↔
    FixedProfile.bad (data R context) (doneAt R context skip) (receipts R context skip desk script)
      (realize A R context skip desk script h) R.decode (asks R context) w := by
  change failed R A.child (finish A context w) = true ↔ _
  rw [failed,decide_eq_true_eq]
  exact exists_congr fun i => and_congr
    (show R.complete (context w) i ↔ doneAt R context skip w i from
      ⟨fun e => ⟨ok,e⟩,fun h' => h'.2⟩) Iff.rfl

end CST2.CheckedLog
#print axioms CST2.CheckedLog.detected
