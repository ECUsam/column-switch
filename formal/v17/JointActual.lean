import JointBook

/-! For the stamped experiment the two conditional histograms agree
exactly. All finite enumerations below are arbitrary. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointLedger
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram
set_option maxHeartbeats 390000
set_option maxRecDepth 16800

variable {X H S B U K P V : Type} {t : ℕ} {l : Label} {r : Profile}
    [Fintype X] [Nonempty X] [Nonempty U] [DecidableEq K]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan c ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan c ht owner)}

variable (a : Checks plan c ht owner M s D r)
  [Fintype (Index K t)]
  [∀ j, Fintype (Side l t K X (Bank plan c l ht) j)]
  [∀ j, Fintype (Cells plan c ht owner j)]

omit [∀ j, Fintype (Cells plan c ht owner j)] in
theorem joint : KeyRefine.Joint (ledger plan c ht owner a) (law plan c l ht)
    (group owner) (read owner X (Bank plan c l ht)) Unit :=
  JointCount.count (ledger plan c ht owner a) (law plan c l ht)
    (group owner) (read owner X (Bank plan c l ht))
    (aux plan c ht) (packed plan c ht owner a)

def context := JointCount.ctx (ledger plan c ht owner a) (law plan c l ht)
  (group owner) (read owner X (Bank plan c l ht)) (aux plan c ht)

def layout : Layout (ledger plan c ht owner a) (context plan c ht owner a) (law plan c l ht) :=
  JointCount.view (ledger plan c ht owner a) (law plan c l ht)
    (group owner) (read owner X (Bank plan c l ht))
    (aux plan c ht) (packed plan c ht owner a)

omit [∀ j, Fintype (Side l t K X (Bank plan c l ht) j)] in
theorem matchesKeys :
    KeyRefine.Matches (ledger plan c ht owner a) (law plan c l ht)
      (group owner) (read owner X (Bank plan c l ht))
      (context plan c ht owner a) (layout plan c ht owner a) :=
  JointCount.matched (ledger plan c ht owner a) (law plan c l ht)
    (group owner) (read owner X (Bank plan c l ht))
    (aux plan c ht) (packed plan c ht owner a)

end CST2.JointLedger
#print axioms CST2.JointLedger.joint
#print axioms CST2.JointLedger.matchesKeys
