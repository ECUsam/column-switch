import ProtocolRun
import ReadGraphFramesExact

/-! Specialize to a fixed framed setup key. The choice of field
enumeration is explicit. Swift numbers nonzero elements and Dense16
numbers pairs of base field coordinates. -/
open scoped Classical
noncomputable section
namespace CST2.BearRun
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram TensorProfile GeneratedSetup PathOpening JointLedger
open AuditProgram
set_option maxHeartbeats 2000000
set_option maxRecDepth 14500

def bits : Family → ℕ
  | .dense => 32
  | .swift => 64

def lanes : Family → ℕ
  | .dense => 42
  | .swift => 21

abbrev Limb (u : Family) := Fin (2^bits u)

def split : (u : Family) → PadKey.Block ≃ (Fin (lanes u) → Limb u)
  | .dense => KeyWords.bear
  | .swift => KeyWords.gold

def Numbering (F : Type) [Field F] (p : ℕ) : Family → Type
  | .dense => Fin p × Fin p ≃ F
  | .swift => Fin (p^2-1) ≃ Fˣ

variable {F L H S B U K P V A C R : Type} {t a b : ℕ} {l : Label}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    [Nonempty U] [DecidableEq K] [Fintype K]
    {p : ℕ} {u : Family} (hp : GeneratedSetup.Prime p)

def standard (q : Fintype.card F = p^2) : (u : Family) → Numbering F p u
  | .dense => GeneratedSchedule.coordinates q
  | .swift => GeneratedSchedule.units q

include hp in
theorem cardinal (code : Numbering F p u) : Fintype.card F = p^2 := by
  cases u with
  | dense => exact GeneratedSchedule.field_size code
  | swift => exact GeneratedSchedule.unit_size hp code

def sampler (hp : GeneratedSetup.Prime p) :
    (u : Family) → Numbering F p u → LimbProduct.Schedule (Limb u) (World F u)
  | .dense, e => GeneratedSchedule.dense31 hp e
  | .swift, e => GeneratedSchedule.swift62 hp e

variable [CharP F p]
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (c : Other (Private (World F u)) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan (logged c) ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan (logged c) ht owner)}
    (ev : AuditBookJoint.Evidence plan (logged c) ht owner M s D)
    (k : Key) (code : Numbering F p u)
    (d : OpeningFile.Format U A S B R F L C a b p u)
    (rates : PhaseDeskRates.Rates D (profile u p))
    (select : PhaseDeskRates.Parser V D (profile u p))

def parse (l : Label) (t : ℕ) :=
  ReadGraph.parse (JointSelect.addr l t k) (split u) (sampler hp u code)

theorem paper
    (visits : ProtocolRun.Visited plan c ht owner (JointSelect.addr l t k) (split u)
      (sampler hp u code) d hp rates select (M:=M) (s:=s))
    (lo : 1 ≤ t) :
    PermBridge.mass t (program plan (logged c))
      (OpeningEvent.event d (parse hp k code l t) ev.child) <
      (875020/1000000)*t/WorkBudget.K := by
  let _ : ∀ j, Fintype (Cells plan (logged c) ht owner j) := by
    intro j
    let _ : Fintype (StreamGroup.Cell (group owner) j) :=
      Fintype.ofInjective Subtype.val Subtype.val_injective
    let _ : Fintype (StreamGroup.Cell (group owner) j → PadKey.Block) := by
      infer_instance
    let _ : Fintype (JointProgram.Bank plan (logged c) l ht) := by
      let g := JointCoin.index (laws plan (logged c) l ht)
      let r := Classical.arbitrary (Coins (World F u) t)
      exact Fintype.ofInjective (fun b => g.symm (r,b)) fun _ _ h =>
        congrArg Prod.snd (g.symm.injective h)
    let _ : Fintype (Side l t K (World F u) (JointProgram.Bank plan (logged c) l ht) j) :=
      JointSpace.side j
    unfold Cells JointSpace.Y
    infer_instance
  let _ : ∀ j, Nonempty (Cells plan (logged c) ht owner j) := by
    intro j
    unfold Cells JointSpace.Y
    infer_instance
  exact ProtocolRun.paper plan c ht owner ev (JointSelect.addr l t k) (split u)
    (sampler hp u code) d hp (cardinal hp code) rates select visits lo

end CST2.BearRun
#print axioms CST2.BearRun.cardinal
#print axioms CST2.BearRun.paper
