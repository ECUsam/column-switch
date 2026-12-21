import StreamPull
import RawProfile

/-! Two ways to establish the input of RawProfile.paper. One can
construct the instruction traces directly. Alternatively, use a
framed implementation of the original ideal-permutation program and
refine the sample into an equally weighted product of protocol coins.
Only finished records and the assigned graph are compared in this route.
The existence of a compatible product layout is a separate obligation. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FramedProfile
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView PathOpening
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200

variable {J S B H P V I F K C U : Type} [DecidableEq J] {Y : J → Type}
  {t a b : ℕ} {r : Profile} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [Fintype C]
  {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}

open CheckedLog RawProfile StreamFramed

structure Sampled (l : Label) (t : ℕ) (c : Experiment S B U) where
  n : ℕ
  pos : 0 < n
  out : Sample l t n → End S B U
  graph : Sample l t n → Graph
  trace : RawTrace.Run xorRate t out graph ∅ c univ
  times : ∀ w, PermSteps.Later xorRate ∅ (graph w) ∧ (graph w).card ≤ t
  read : ∀ w k j z, PermLog.Trace xorRate (graph w) z (PadKey.reversePath l (k,j)) →
    ∃ h : (PadKey.reversePath l (k,j)).length ≤ t, z.1 = (w.1 ⟨(k,j),h⟩).1

theorem sample [Nonempty U] (l : Label) (ht : t ≤ 2^128) (c : Experiment S B U) :
    Nonempty (Sampled l t c) := by
  let _ : Nonempty (End S B U) := ⟨⟨Classical.arbitrary U,0,Fin.elim0⟩⟩
  obtain ⟨n,hn,f,g,tr,times,rd,_⟩ := StreamFramed.run l ht c
  exact ⟨⟨n,hn,f,g,tr,times,rd⟩⟩

variable [∀ j, Fintype (Y j)] [Fintype J]
  (A : Ledger M s D r t S B) (context : executions Y → U)
  {c : Experiment S B U} (law : Sampled A.l t c)

structure Layout where
  pick : executions Y → Sample A.l t law.n
  copies : ℕ
  balance : StreamPull.Regular pick copies
  result : ∀ w, finish A context w = law.out (pick w)
  edges : ∀ w, A.graph w = law.graph (pick w)

variable (layout : Layout A context law)
include layout in
theorem trace : RawTrace.Run xorRate t (finish A context) A.graph ∅ c univ :=
  StreamPull.everywhere layout.pick layout.balance law.trace
    (fun w => ⟨layout.result w,layout.edges w⟩)

theorem reads (w : executions Y) (k : Key) (j : ℕ) (z : PadKey.Block × PermPath.Capacity)
    (h : PermLog.Trace xorRate (A.graph w) z (PadKey.reversePath A.l (k,j))) :
    ∃ he : (PadKey.reversePath A.l (k,j)).length ≤ t,
        z.1 = ((layout.pick w).1 ⟨(k,j),he⟩).1 := by
  rw [layout.edges w] at h
  exact law.read _ _ _ _ h

variable [∀ j, Nonempty (Y j)]
include layout in
theorem paper (R : Reader U I S B V F K C a b)
    (E : SetupUnion.Events (executions Y) r)
    (desk : PhaseKeys.Desk D r)
    (script : PhaseHook.Schedule M s D desk (data R context)
      (doneAt R context (SetupUnion.bad E)) t)
    (head : ∀ w i, ¬SetupUnion.bad E w → R.complete (context w) i →
      Head (R.transcript (context w) i))
    (ht : 1 ≤ t) (htK : t ≤ 2^128) :
    PermBridge.mass t c (fun z => failed R A.child z = true) <
      (875020/1000000)*t/WorkBudget.K :=
  RawProfile.paper A R context E desk script c (trace A context law layout) head ht htK

end CST2.FramedProfile
#print axioms CST2.FramedProfile.sample
#print axioms CST2.FramedProfile.trace
#print axioms CST2.FramedProfile.reads
#print axioms CST2.FramedProfile.paper
