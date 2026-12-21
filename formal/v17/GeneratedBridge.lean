import JointPublic
import GeoPaper

/-! Link the actual matrix sampler to the fixed-profile theorem.
No exposure record, terminal list bound, arithmetic certificate, or
probability estimate is an argument here. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.GeneratedBridge
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView PathOpening
open CheckedLog RawProfile TensorSetup TensorProfile FramedProfile
open GeneratedSetup
set_option maxHeartbeats 4000000
set_option maxRecDepth 12500

variable {F E Ω : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Ω] [Nonempty Ω]

def rows (u : Family) (e : Ω ≃ World F u × E) : Matrices Ω F := by
  let _ := JointPublic.enumerate (World F u) e
  let _ := JointPublic.inhabited (World F u) e
  exact tables u e

theorem rate (p : ℕ) [CharP F p] (hp : GeneratedSetup.Prime p) (q : Fintype.card F = p^2)
    (u : Family) (e : Ω ≃ World F u × E) :
    ProductAverage.prob (fun w => ¬Lists (rows u e) p u w) ≤ (profile u p).setup := by
  let _ := JointPublic.enumerate (World F u) e
  let _ := JointPublic.inhabited (World F u) e
  exact GeneratedSetup.lists hp q u e

variable {J S B H P V I K C U : Type} [DecidableEq J] {Y : J → Type}
  {t a b : ℕ} [Field K] [Algebra F K] [Fintype K] [Fintype C]
  {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
  [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [Fintype J]

theorem paper (p : ℕ) [CharP F p] (hp : GeneratedSetup.Prime p) (q : Fintype.card F = p^2)
    (u : Family) (A : Ledger M s D (profile u p) t S B) (R : Reader U I S B V F K C a b)
    (context : executions Y → U) (e : executions Y ≃ World F u × E)
    (desk : PhaseKeys.Desk D (profile u p))
    (steps : ∀ w i, R.complete (context w) i → Lists (rows u e) p u w →
      setupOK (R.transcript (context w) i) → (opening (R.transcript (context w) i)).accept →
      PhaseHook.Script M s D desk w t (entries (R.transcript (context w) i)))
    (c : Experiment S B U) (law : Sampled A.l t c)
    (layout : Layout A context law)
    (cols : ∀ w i, R.complete (context w) i →
      Columns (R.transcript (context w) i) ((rows u e).head w) (profile u p).head.T)
    (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    PermBridge.mass t c (fun z => failed R A.child z = true) <
      (875020/1000000)*t/WorkBudget.K := by
  let _ := JointPublic.enumerate (World F u) e
  let _ := JointPublic.inhabited (World F u) e
  exact GeoPaper.paper p u A R context _ (GeneratedSetup.proof hp q u e)
    desk steps c law layout cols (GeneratedSetup.field hp q) ht htK

end CST2.GeneratedBridge
#print axioms CST2.GeneratedBridge.rate
#print axioms CST2.GeneratedBridge.paper
