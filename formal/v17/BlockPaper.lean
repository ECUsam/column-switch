import BlockColumns
import BlockEvents
import FramedProfile

/-! Block with the actual seeded head and its six-layer random matrix.
The 24 tail estimates remain parameters. The visible head columns
must be the indicated images of the generated rows. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockPaper
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView PathOpening Tensor
open CheckedLog RawProfile FramedProfile BlockVandermonde
set_option maxHeartbeats 7800000
set_option maxRecDepth 27000

variable {J S B H P V I F K C U : Type} [DecidableEq J] {Y : J → Type}
  {t a b : ℕ} {r : Profile} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype C]
  {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}


variable [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [Fintype J]


variable {Z : Type} [Fintype Z] [Nonempty Z]

def bear (p g : ℕ) := (p = 2013265921 ∧ g = 31) ∨ (p = 2130706433 ∧ g = 3)

theorem headRisk (F : Type) [Field F] [Fintype F] (p g : ℕ) [CharP F p]
    (h : bear p g) (q : Fintype.card F = p^2) :
    BlockDistribution.risk (seed F p g) < 1/(2:ℚ)^165 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact BlockCertified.baby F q
  · exact BlockCertified.koala F q

structure Columns (o : Transcript F K C a b) (G : Fin 262144 → Fin 32768 → F) where
  threshold : o.T = 98424
  limit : o.L = 2455
  addr : Fin o.visible ↪ Fin 262144
  basis : (Fin 32768 → F) →ₗ[F] (Word Bool b → F)
  onto : Function.Surjective basis
  atRow : ∀ j, o.D j = basis (G (addr j))

theorem paper (p g : ℕ) [CharP F p] (h : bear p g) (q : Fintype.card F = p^2)
    (A : Ledger M s D (WorkNumbers.block p) t S B) (R : Reader U I S B V F K C a b)
    (context : executions Y → U) (e : executions Y ≃ BlockEvents.Slopes F (Fin 4096) × Z)
    (tail : Fin 24 → executions Y → Prop) (htail : ∀ i, ProductAverage.prob (tail i) ≤ 1/(2:ℚ)^160)
    (desk : PhaseKeys.Desk D (WorkNumbers.block p))
    (steps : ∀ w i, R.complete (context w) i → (∀ j, ¬tail j w) →
      setupOK (R.transcript (context w) i) → (opening (R.transcript (context w) i)).accept →
      PhaseHook.Script M s D desk w t (entries (R.transcript (context w) i)))
    (c : Experiment S B U) (law : Sampled A.l t c) (layout : Layout A context law)
    (cols : ∀ w i, R.complete (context w) i →
      Columns (R.transcript (context w) i) (BlockColumns.A (seed F p g) (e w).1))
    (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    PermBridge.mass t c (fun z => failed R A.child z = true) <
      (875020/1000000)*t/WorkBudget.K := by
  have risk := headRisk F p g h q
  let E := BlockEvents.events (seed F p g) p risk e tail htail
  let plan : PhaseHook.Schedule M s D desk (data R context) (doneAt R context (SetupUnion.bad E)) t :=
    fun w i u => steps w i u.1.2
      (BlockEvents.tails _ _ risk e tail htail w u.1.1) u.2.1 u.2.2
  refine RawProfile.paper A R context E desk plan c (trace A context law layout) ?_ ht htK
  intro w i hw hi
  have ok := BlockEvents.safe _ _ risk e tail htail w hw
  let col := cols w i hi
  have big : 2455 < p^2 := by
    rcases h with ⟨h₀,_⟩|⟨h₀,_⟩ <;> rw [h₀] <;> decide
  exact BlockColumns.head (seed F p g) (e w).1 ok _ col.threshold col.limit
    (by rw [col.limit,q]; exact big) col.addr col.basis col.onto col.atRow

end CST2.BlockPaper
#print axioms CST2.BlockPaper.headRisk
#print axioms CST2.BlockPaper.paper
