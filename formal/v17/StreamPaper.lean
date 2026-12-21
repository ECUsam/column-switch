import SamplerRead
import JointPaper
import GeneratedSchedule

/-! In this variant the public matrices are those parsed from distinct
rate blocks. Only words actually consumed have to appear in the trace.
The X coordinate is a spare completion seed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamPaper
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


variable {W : Type} [Fintype W] [Nonempty W] {n m : ℕ}
  (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))
  (P₀ : LimbProduct.Schedule W (World F u))
abbrev direct (F : Type) [Field F] [Fintype F] (u : Family) :=
  GeneratedSetup.tables u (GeneratedRates.unit (World F u))
theorem paper (hp : GeneratedSetup.Prime p) (q : Fintype.card F = p^2)
    (reader : Reader U I S B R F L C a b) (desk : PhaseKeys.Desk D (profile u p))
    (completed : ∀ w i, reader.complete (context plan c ht owner book w) i →
      ∃ x, SamplerRead.Parsed addr e P₀ (JointProgram.edges plan c ht owner w) x)
    (steps : ∀ w i, reader.complete (context plan c ht owner book w) i →
      ∀ x, SamplerRead.Parsed addr e P₀ (JointProgram.edges plan c ht owner w) x →
      Lists (direct F u) p u x →
      setupOK (reader.transcript (context plan c ht owner book w) i) →
      (opening (reader.transcript (context plan c ht owner book w) i)).accept →
      PhaseHook.Script M s D desk w t
        (entries (reader.transcript (context plan c ht owner book w) i)))
    (cols : ∀ w i, reader.complete (context plan c ht owner book w) i →
      ∀ x, SamplerRead.Parsed addr e P₀ (JointProgram.edges plan c ht owner w) x →
      Columns (reader.transcript (context plan c ht owner book w) i)
        ((direct F u).head x) (profile u p).head.T)
    (lo : 1 ≤ t) :
    PermBridge.mass t (program plan c) (fun z => failed reader book.child z = true) <
      (875020/1000000)*t/WorkBudget.K := by
  let f := SamplerRead.pick owner addr e plan c ht P₀
  refine GeneratedBridge.paper p hp q u (ledger plan c ht owner book) reader
    (context plan c ht owner book) f desk ?_ (program plan c) (law plan c l ht)
    (layout plan c ht owner book) ?_ lo ht
  · intro w i hi good
    let x := (completed w i hi).choose
    have hx := (completed w i hi).choose_spec
    have he : (f w).1 = x := SamplerRead.read owner addr e plan c ht P₀ w x hx
    exact steps w i hi x hx (SamplerRead.lists u p f w x he good)
  · intro w i hi
    let x := (completed w i hi).choose
    have hx := (completed w i hi).choose_spec
    have he : (f w).1 = x := SamplerRead.read owner addr e plan c ht P₀ w x hx
    rw [(SamplerRead.point u f w x he).1]
    exact cols w i hi x hx

end CST2.StreamPaper
#print axioms CST2.StreamPaper.paper
