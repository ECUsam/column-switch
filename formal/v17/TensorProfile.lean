import TensorSetup
import RawProfile

/-! Specialization to the two three-table families. No SetupUnion.Events
argument, no transcript list-bound or failure-rate hypothesis. The
remaining setup data are the local exposures and integer checks. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TensorProfile
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView PathOpening
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200

variable {J S B H P V I F K C U : Type} [DecidableEq J] {Y : J → Type}
  {t a b : ℕ} {r : Profile} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype C]
  {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}

open CheckedLog RawProfile TensorSetup Tensor CodeProject

inductive Family
  | swift
  | dense

variable {Ω : Type} [Fintype Ω]

def profile (u : Family) (p : ℕ) :=
  match u with
  | .swift => WorkNumbers.swift p
  | .dense => WorkNumbers.dense16 p

def Evidence (A : Matrices Ω F) : Family → Type
  | .swift => Swift A
  | .dense => Dense A

def events (A : Matrices Ω F) (p : ℕ) :
    (u : Family) → Evidence A u → SetupUnion.Events Ω (profile u p)
  | .swift, h => swiftEvents A p h
  | .dense, h => denseEvents A p h

def Lists (A : Matrices Ω F) (p : ℕ) (u : Family) (w : Ω) :=
  scalarList (A.head w) (profile u p).head.T 2530 ∧
    scalarList (A.mid w) (match u with | .swift => 8932 | .dense => 7800) 2530 ∧
    scalarList (A.last w) (profile u p).last.T 2530

theorem lists (A : Matrices Ω F) (p : ℕ) (u : Family) (e : Evidence A u)
    (w : Ω) (hw : ¬SetupUnion.bad (events A p u e) w) : Lists A p u w := by
  cases u with
  | swift => exact swift_lists A (p:=p) (h:=e) hw
  | dense => exact dense_lists A (p:=p) (h:=e) hw

structure Columns (o : Transcript F K C a b) (G : Fin 65536 → Fin 16384 → F)
    (T : ℕ) where
  threshold : o.T = T
  limit : o.L = 2530
  addr : Fin o.visible ↪ Fin 65536
  basis : (Fin 16384 → F) →ₗ[F] (Word Bool b → F)
  onto : Function.Surjective basis
  atRow : ∀ j, o.D j = basis (G (addr j))

theorem head {o : Transcript F K C a b} {G : Fin 65536 → Fin 16384 → F}
    {T : ℕ} (c : Columns o G T) (l : scalarList G T 2530)
    (hq : 2530 < Fintype.card F) : Head o := by
  exact .generated G (by rw [c.threshold,c.limit]; exact l) (by rw [c.limit]; exact hq)
    c.addr c.basis c.onto c.atRow

variable [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] [Fintype J]

theorem paper (p : ℕ) (u : Family)
    (A : Ledger M s D (profile u p) t S B) (R : Reader U I S B V F K C a b)
    (context : executions Y → U) (tables : Matrices (executions Y) F)
    (proof : Evidence tables u) (desk : PhaseKeys.Desk D (profile u p))
    (steps : ∀ w i, R.complete (context w) i → Lists tables p u w →
      setupOK (R.transcript (context w) i) → (opening (R.transcript (context w) i)).accept →
      PhaseHook.Script M s D desk w t (entries (R.transcript (context w) i)))
    (c : Experiment S B U) (run : RawTrace.Run xorRate t (finish A context) A.graph ∅ c univ)
    (cols : ∀ w i, R.complete (context w) i →
      Columns (R.transcript (context w) i) (tables.head w) (profile u p).head.T)
    (hq : 2530 < Fintype.card F) (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    PermBridge.mass t c (fun z => failed R A.child z = true) <
      (875020/1000000)*t/WorkBudget.K := by
  let E := events tables p u proof
  have good := lists tables p u proof
  let plan : PhaseHook.Schedule M s D desk (data R context) (doneAt R context (SetupUnion.bad E)) t :=
    fun w i h => steps w i h.1.2 (good w h.1.1) h.2.1 h.2.2
  exact RawProfile.paper A R context E desk plan c run
    (fun w i hw hi => head (cols w i hi) (good w hw).1 hq) ht htK

end CST2.TensorProfile
#print axioms CST2.TensorProfile.lists
#print axioms CST2.TensorProfile.head
#print axioms CST2.TensorProfile.paper
