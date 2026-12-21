import OpeningRun
import OpeningEvent
import PhaseBuild

/-! Bound failure on the actual enumerated finite file. Only successful
decodes of a real slot need phase evidence. In particular there is no
default transcript, graph equality, parse, column or setupOK premise. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.OpeningLift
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
    {W : Type} [Fintype W]  {n m : ℕ}
    (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))
    (P₀ : LimbProduct.Schedule W (World F u))
    (d : OpeningFile.Format U A S B R F L C a b p u)

def file (w : executions (Cells plan (logged c) ht owner)) : U :=
  ((law plan (logged c) l ht).out (JointProgram.sample plan (logged c) ht owner w)).context.2

def Obligations
    (read : executions (Cells plan (logged c) ht owner) → Transcript F L C a b → Prop) : Prop :=
  ∀ w x, ReadGraph.parse addr e P₀ (JointProgram.edges plan (logged c) ht owner w) = some x →
    ∀ j : Fin (d.items (file plan c ht owner w)).length, ∀ r,
    d.unpack ((d.items (file plan c ht owner w)).get j) x = some r →
    Lists (StreamPaper.direct F u) p u x → (opening (HeadRead.read r.input)).accept →
    read w (HeadRead.read r.input)


omit [Fintype (Index K t)] [∀ j, Fintype (Cells plan (logged c) ht owner j)] in
theorem result_eq (w : executions (Cells plan (logged c) ht owner)) :
    (context plan (logged c) ht owner book w).2 = file plan c ht owner w := rfl

theorem observed (read : executions (Cells plan (logged c) ht owner) → Transcript F L C a b → Prop)
    (h : Obligations plan c ht owner addr e P₀ d read)
    (w : executions (Cells plan (logged c) ht owner)) (i : OpeningFile.Index d)
    (hi : OpeningRun.ready plan c ht owner book addr e P₀ d w i)
    (x : World F u) (hx : SamplerRead.Parsed addr e P₀ (JointProgram.edges plan (logged c) ht owner w) x)
    (good : Lists (StreamPaper.direct F u) p u x)
    (ha : (opening (OpeningFile.tr d i)).accept) : read w (OpeningFile.tr d i) := by
  have eq := OpeningRun.unique plan c ht owner book addr e P₀ d w i hi x hx
  subst x
  have parsed := (ReadGraph.correct addr e P₀ _ _
      (OpeningRun.validGraph plan c ht owner w)).mpr hx
  have hh := h w i.seed parsed
  have he := hi.1.trans (result_eq plan c ht owner book w)
  rw [← he] at hh
  exact hh i.ix (OpeningFile.get d i) (OpeningFile.unpacked d i) good ha

end CST2.OpeningLift
#print axioms CST2.OpeningLift.result_eq
#print axioms CST2.OpeningLift.observed
