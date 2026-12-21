import JointProgram
import JointCount

/-! All tree rows and all edges are produced by the program.
Only application-level typing, registration and spending facts
are retained in the ledger. No record agreement is assumed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointLedger
open ConcreteTrace FramedKey StreamFramed StreamGroup PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram
set_option maxHeartbeats 560000
set_option maxRecDepth 16800

variable {X H S B U K P V : Type} {t : ℕ} {l : Label} {r : Profile}
    [Fintype X] [Nonempty X] [Nonempty U] [DecidableEq K]
    (plan : TreeProgram.Plan (Private X) H S B digest t)
    (c : Other (Private X) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan c ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan c ht owner)}

abbrev planOn :=
  JointPlan.adapt plan (atRest (X:=X) (B:=Bank plan c l ht) owner)

abbrev coins := TreeSlots.iso (slot K t) (tree owner X (Bank plan c l ht))

structure Checks (M : FreshOrder.Machine (Cells plan c ht owner) V) (s : V)
    (D : GatePath.Codec P (Cells plan c ht owner)) (r : Profile) where
  hr : r ∈ profiles
  R : Type
  labels : GateTape.Labels P R
  serial : Index K t ↪ GateCodec.Input P R
  kinds : ∀ k, GateCodec.decode (serial k) = D.decode k
  addr : executions (Cells plan c ht owner) → Fin t → Key
  first : ∀ w, IssuedKeys.Seen M s D l (GateTape.message l labels ∘ serial) w
    (JointProgram.edges plan c ht owner w) (addr w)
  record : TreeSpent.Book (planOn plan c ht owner)
  child : B → Bool → digest
  extra : executions (Cells plan c ht owner) → ℕ
  close : ∀ w, TreeSpent.Closed (planOn plan c ht owner) record (coins plan c ht owner w)
    (GateTiming.run M s D t w).keys (extra w)
  budget : ∀ w, (TreeProgram.machine (planOn plan c ht owner)).m (coins plan c ht owner w) +
    (JointProgram.edges plan c ht owner w).card + extra w + (GateTiming.run M s D t w).work.card ≤ t

variable (a : Checks plan c ht owner M s D r)

abbrev ledger : Ledger M s D r t S B where
  hr := a.hr
  l := l
  R := a.R
  labels := a.labels
  serial := a.serial
  kinds := a.kinds
  addr := a.addr
  graph := JointProgram.edges plan c ht owner
  first := a.first
  slot := slot K t
  read := tree owner X (Bank plan c l ht)
  State := H
  tree := planOn plan c ht owner
  record := a.record
  child := a.child
  extra := a.extra
  close := a.close
  budget := a.budget

abbrev aux : OtherCoins l t K X (Bank plan c l ht) ≃ Spare l t (law plan c l ht).n :=
  spare (JointCoin.index (laws plan c l ht))

theorem point (w : executions (Cells plan c ht owner)) :
    FramedLayout.logRows (ledger plan c ht owner a) w =
      FramedLayout.sampleRows (ledger plan c ht owner a) (law plan c l ht)
        (JointProgram.sample plan c ht owner w) := by
  apply Prod.ext
  · change List.ofFn (LedgerView.lines (ledger plan c ht owner a) w) =
      List.ofFn ((law plan c l ht).out (JointProgram.sample plan c ht owner w)).entries
    obtain ⟨u,hu⟩ := JointProgram.records plan c ht owner w
    rw [hu]
    exact JointPlan.rows plan (atRest owner) (coins plan c ht owner w)
  · rfl

theorem packed (v : Address l t → PadKey.Block) (u : OtherCoins l t K X (Bank plan c l ht)) :
    FramedLayout.logRows (ledger plan c ht owner a)
      ((StreamGroup.pack (group owner) (read owner X (Bank plan c l ht))).symm (v,u)) =
    FramedLayout.sampleRows (ledger plan c ht owner a) (law plan c l ht)
      (StreamGlobal.factor.symm (v,aux plan c ht u)) := by
  exact (point plan c ht owner a _).trans (congrArg
    (FramedLayout.sampleRows (ledger plan c ht owner a) (law plan c l ht))
    (JointProgram.unpack plan c ht owner v u))


end CST2.JointLedger
#print axioms CST2.JointLedger.point
#print axioms CST2.JointLedger.packed
