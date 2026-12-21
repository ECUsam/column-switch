import GeneratedBridge

/-! One terminal theorem with both the constructed sampler and
the generated matrix source. The setup source is the public X factor
in the tree initialization. A serialized implementation must still
justify its interpretation of openings and the ledger checks. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.JointPaper
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram TensorProfile GeneratedSetup PathOpening JointLedger
set_option maxHeartbeats 1100000
set_option maxRecDepth 13500

variable {F L H S B U K P V I C R : Type} {t a b : ℕ} {l : Label}
    [Field F] [Fintype F] [DecidableEq F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    [Nonempty U] [DecidableEq K]
    (p : ℕ) [CharP F p] (u : Family)
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (c : Other (Private (World F u)) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan c ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan c ht owner)}
    (book : Checks plan c ht owner M s D (profile u p))
    [Fintype (Index K t)]
    [∀ j, Fintype (Cells plan c ht owner j)]
    [∀ j, Nonempty (Cells plan c ht owner j)]

abbrev setup := GeneratedBridge.rows u
  (JointPublic.split owner (World F u) (Bank plan c l ht))

theorem paper (hp : GeneratedSetup.Prime p) (q : Fintype.card F = p^2)
    (reader : Reader U I S B R F L C a b) (desk : PhaseKeys.Desk D (profile u p))
    (steps : ∀ w i, reader.complete (context plan c ht owner book w) i →
      Lists (setup u plan c ht owner) p u w →
      setupOK (reader.transcript (context plan c ht owner book w) i) →
      (opening (reader.transcript (context plan c ht owner book w) i)).accept →
      PhaseHook.Script M s D desk w t
        (entries (reader.transcript (context plan c ht owner book w) i)))
    (cols : ∀ w i, reader.complete (context plan c ht owner book w) i →
      Columns (reader.transcript (context plan c ht owner book w) i)
        ((setup u plan c ht owner).head w) (profile u p).head.T)
    (lo : 1 ≤ t) :
    PermBridge.mass t (program plan c) (fun z => failed reader book.child z = true) <
      (875020/1000000)*t/WorkBudget.K :=
  GeneratedBridge.paper p hp q u (ledger plan c ht owner book) reader
    (context plan c ht owner book)
    (JointPublic.split owner (World F u) (Bank plan c l ht))
    desk steps (program plan c) (law plan c l ht)
    (layout plan c ht owner book) cols lo ht

end CST2.JointPaper
#print axioms CST2.JointPaper.paper
