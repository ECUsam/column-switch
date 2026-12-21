import GeoSetup
import FramedLayout

/-! The two tensor profiles with generated arithmetic certificates
and the common simulation. Only the local exposure descriptions,
the correspondence of records, the scripts and the column map remain. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GeoPaper
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView PathOpening
open CheckedLog RawProfile TensorSetup TensorProfile FramedProfile
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000

variable {J S B H P V I F K C U : Type} [DecidableEq J] {Y : J → Type}
  {t a b : ℕ} {r : Profile} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype C]
  {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}


variable [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [Fintype J]

theorem paper (p : ℕ) (u : Family)
    (A : Ledger M s D (profile u p) t S B) (R : Reader U I S B V F K C a b)
    (context : executions Y → U) (tables : Matrices (executions Y) F)
    (cert : GeoSetup.Witness tables u) (desk : PhaseKeys.Desk D (profile u p))
    (steps : ∀ w i, R.complete (context w) i → Lists tables p u w →
      setupOK (R.transcript (context w) i) → (opening (R.transcript (context w) i)).accept →
      PhaseHook.Script M s D desk w t (entries (R.transcript (context w) i)))
    (c : Experiment S B U) (law : Sampled A.l t c)
    (layout : Layout A context law)
    (cols : ∀ w i, R.complete (context w) i →
      Columns (R.transcript (context w) i) (tables.head w) (profile u p).head.T)
    (hq : GeoSetup.Bear (Fintype.card F)) (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    PermBridge.mass t c (fun z => failed R A.child z = true) <
      (875020/1000000)*t/WorkBudget.K := by
  exact TensorProfile.paper p u A R context tables (GeoSetup.evidence tables hq u cert)
    desk steps c (trace A context law layout) cols (GeoSetup.large hq) ht htK

end CST2.GeoPaper
#print axioms CST2.GeoPaper.paper
