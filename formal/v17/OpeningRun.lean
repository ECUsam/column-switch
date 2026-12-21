import OpeningFile
import AuditProgram
import ReadGraph

/-! The observed transcript determines the setup, visible columns
and head parameters. No log, parse or column agreement is supplied. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.OpeningRun
open ConcreteTrace FramedKey StreamFramed PermPath TreeMachine
open JointSpace FramedProfile RawProfile CheckedLog WorkNumbers LedgerView
open JointProgram TensorProfile GeneratedSetup PathOpening JointLedger
open AuditProgram
set_option maxHeartbeats 4400000
set_option maxRecDepth 16200

variable {F L H S B U K P V A C R : Type} {t a b : ℕ} {l : Label}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    [Nonempty U] [DecidableEq K]
    {p : ℕ} {u : Family}
    (plan : TreeProgram.Plan (Private (World F u)) H S B digest t)
    (c : Other (Private (World F u)) digest t → Query U)
    (ht : t ≤ 2^128) (owner : Address l t → K)
    {M : FreshOrder.Machine (Cells plan (logged c) ht owner) V} {s : V}
    {D : GatePath.Codec P (Cells plan (logged c) ht owner)}
    (book : Checks plan (logged c) ht owner M s D (profile u p))
    [Fintype (Index K t)]
    [∀ j, Fintype (Cells plan (logged c) ht owner j)]
    {W : Type} [Fintype W] {n m : ℕ}
    (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))
    (P₀ : LimbProduct.Schedule W (World F u))
    (d : OpeningFile.Format U A S B R F L C a b p u)

abbrev terminal := context plan (logged c) ht owner book
abbrev reader := OpeningFile.reader d (ReadGraph.parse addr e P₀)
abbrev ready (w : executions (Cells plan (logged c) ht owner)) (i : OpeningFile.Index d) :=
  (reader addr e P₀ d).complete (terminal plan c ht owner book w) i

variable (w : executions (Cells plan (logged c) ht owner)) (i : OpeningFile.Index d)

omit [DecidableEq K] [Fintype (Index K t)] [∀ j, Fintype (Cells plan (logged c) ht owner j)] in
theorem validGraph :
    PermSteps.Later xorRate ∅ (JointProgram.edges plan (logged c) ht owner w) :=
  ((law plan (logged c) l ht).times _).1

theorem iff_parsed :
    ready plan c ht owner book addr e P₀ d w i ↔
      i.result = (terminal plan c ht owner book w).2 ∧
      SamplerRead.Parsed addr e P₀ (JointProgram.edges plan (logged c) ht owner w) i.seed := by
  change (_ ∧ ReadGraph.parse addr e P₀ (context plan (logged c) ht owner book w).1 =
    some i.seed) ↔ _
  rw [AuditProgram.graph plan c ht owner book w,
    ReadGraph.correct addr e P₀ _ _ (validGraph plan c ht owner w)]

theorem unique (hi : ready plan c ht owner book addr e P₀ d w i)
    (x : World F u)
    (hx : SamplerRead.Parsed addr e P₀ (JointProgram.edges plan (logged c) ht owner w) x) :
    x = i.seed := by
  have h := (iff_parsed plan c ht owner book addr e P₀ d w i).mp hi
  have he := ReadGraph.correct addr e P₀ _ x (validGraph plan c ht owner w)
  exact Option.some.inj ((he.mpr hx).symm.trans
    ((ReadGraph.correct addr e P₀ _ _ (validGraph plan c ht owner w)).mpr h.2))

def columns (hi : ready plan c ht owner book addr e P₀ d w i)
    (x : World F u)
    (hx : SamplerRead.Parsed addr e P₀ (JointProgram.edges plan (logged c) ht owner w) x) :
    Columns (OpeningFile.tr d i) ((StreamPaper.direct F u).head x) (profile u p).head.T := by
  rw [unique plan c ht owner book addr e P₀ d w i hi x hx]
  exact OpeningFile.cols d i

end CST2.OpeningRun
#print axioms CST2.OpeningRun.validGraph
#print axioms CST2.OpeningRun.iff_parsed
#print axioms CST2.OpeningRun.unique
