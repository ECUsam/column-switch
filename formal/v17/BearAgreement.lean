import OpeningRoot
import BearRun

/-! Simultaneous extraction and conditional agreement over every
completed packet in the actual file. This does not discard local
failures on histories with an invalid full-table anchor. -/
open scoped Classical
noncomputable section
namespace CST2.BearAgreement
open OpeningRoot OpeningFile BearRun TensorProfile GeneratedSetup PathOpening
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace CheckedLog WorkNumbers JointProgram AuditProgram
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

variable {U A S B R F L C : Type} [Field F] [Fintype F] [DecidableEq S]
    [Field L] [Algebra F L] [Fintype L] [Fintype C] {a b p : ℕ} {u : Family}
    (d : OpeningFile.Format U A S B R F L C a b p u) (run : Graph → Option (World F u))
    (child : B → Bool → digest) (z : End S B (Graph × U))

def consistent : Prop :=
  ∀ x, run z.context.1 = some x →
    ∀ r : Packet S B R F L C a b p u x, Accepted d child z r →
      success (HeadRead.read r.input) ∧
      ∀ birth, ¬TreeFreeze.Bad z.entries child birth →
        HeadFrozenRoot.good (source d child z birth r) r.input →
        ∀ r' : Packet S B R F L C a b p u x, Accepted d child z r' →
          r'.archive.tree = r.archive.tree → r'.archive.root = r.archive.root →
          r'.input.z = r.input.z → r'.input.v = r.input.v →
          (opening (HeadRead.read r.input)).out = (opening (HeadRead.read r'.input)).out

theorem exact_event :
    ¬consistent d run child z ↔ OpeningEvent.event d run child z := by
  constructor
  · intro bad
    by_contra no
    refine bad ?_
    intro x hx r ok
    refine ⟨successful d run child z r no hx ok,?_⟩
    intro birth safe good r' ok' ht hr sameZ sameV
    exact OpeningRoot.common d run child z birth r r' no hx ok ok' ht hr safe good sameZ sameV
  · rintro ⟨x,hx,i,r,hr,full,ha,hbad⟩ h
    exact hbad (h x hx r ⟨⟨i,hr⟩,full,ha⟩).1

variable {H K P V : Type} {t : ℕ} {l : Label}
    [Nonempty U] [DecidableEq K] [Fintype K] [CharP F p]
    (hp : GeneratedSetup.Prime p)
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (c : Other (Private (World F u)) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan (logged c) ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan (logged c) ht owner)}
    (ev : AuditBookJoint.Evidence plan (logged c) ht owner M s D)
    (k : Key) (code : Numbering F p u)
    (rates : PhaseDeskRates.Rates D (profile u p))
    (select : PhaseDeskRates.Parser V D (profile u p))

theorem paper
    (visits : ProtocolRun.Visited plan c ht owner (JointSelect.addr l t k) (BearRun.split u)
      (sampler hp u code) d hp rates select (M:=M) (s:=s))
    (lo : 1 ≤ t) :
    PermBridge.mass t (program plan (logged c))
      (fun z => ¬consistent d (parse hp k code l t) ev.child z) <
      (875020/1000000)*t/WorkBudget.K := by
  have he := funext fun z => propext (exact_event d (parse hp k code l t) ev.child z)
  exact lt_of_eq_of_lt (congrArg (PermBridge.mass t (program plan (logged c))) he)
    (BearRun.paper hp plan c ht owner ev k code d rates select visits lo)

end CST2.BearAgreement
#print axioms CST2.BearAgreement.exact_event
#print axioms CST2.BearAgreement.paper
