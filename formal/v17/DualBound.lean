import DualSound

/-! Theorem 5.2 for the parsed three-table Hybrid model.
Result.bad is computed from the list of checked openings and the
extractor's output. All slots charge their own local events. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualBound
open DualDocket DualCharges DualSound DualRegister HybridExperiment
open ProductAverage OnlineLoss HybridBudget HybridOnline
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p t : ℕ} [CharP F p] {c : Config Spec F K p}

section Finite
variable {Ω X : Type} [Fintype Ω] {out : Ω → Result c t}
  {a : Audit out} (v : View Spec X a.gates)

/-- For the ordinary, unordered verifier, specialize the V14 interface
on executions outside the same parser stop used in the budget. -/
theorem soundOff (m : Aligned v) :
    Hybrid.SoundOff v (fun w => (out w).bad)
      (fun w => (out w).code ∨ ¬ HybridTargetsFrame.Ready v.iv (v.logs w)) := by
  intro w ok _ _ clear
  exact ordinary v m w (fun h => ok (.inl h)) (of_not_not fun h => ok (.inr h)) clear

variable [Nonempty Ω] [Fintype X]

/-- Work order is inferred on the ready branch. Only the code charge
appears in the setup estimate. The parser stop is counted once. -/
theorem certified (m : Aligned v) (exec : Exec (Result c t) t 0) (used : Ω → ℕ)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (law : Matches exec out used) (alloc : ∀ w, used w ≤ v.P w)
    (code : prob (fun w => (out w).code) ≤ 14/2^160) :
    realProb exec Result.bad < (843751/1000000)*t/WorkBudget.K :=
  DualReady.certified (S:=0) v exec out used Result.bad _ c.prime h1 ht (Nat.zero_le _)
    law alloc (code.trans (by decide +kernel)) (ordinary v m)

theorem indexed (m : Aligned v) (exec : Exec (Result c t) (t+reserve) 0) (used : Ω → ℕ)
    (first : HybridLocalSetup.Rows Ω 32768 19)
    (second : HybridLocalSetup.Rows Ω 8192 15)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (law : Matches exec out used) (alloc : ∀ w, used w ≤ v.P w + reserve)
    (code : prob (fun w => (out w).code) ≤ 14/2^160) :
    realProb exec Result.bad < (843751/1000000)*t/WorkBudget.K :=
  DualReady.indexed v exec out used Result.bad _ first second c.prime h1 ht
    law alloc code (DualSound.indexed v m _)

end Finite

/-- Both permutation directions, with the same parsed failure predicate
and no extraction or event-cover hypothesis. -/
theorem full {Y R D : Type} [Fintype Y] [Nonempty Y]
    [Fintype R] [Fintype D] [Zero R] [Zero D]
    {out : Space Y t → Result c t} {a : Audit out}
    (run : Run Spec a.gates) (m : Aligned (view run))
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (program : PermProgram.Program (R × D) (Result c t))
    (graph : Space Y t → PermLog.Log R D)
    (cells : PermCells.Nodes mix out run.P graph ∅
      (PermBridge.strategy mix hr hd ht program) univ)
    (code : prob (fun w => (out w).code) ≤ 14/2^160) :
    PermBridge.mass t program Result.bad < (843751/1000000)*t/WorkBudget.K :=
  DualReady.full run mix hr hd ht program out graph cells Result.bad _ c.prime h1 code
    (ordinary (view run) m)

end CST2.DualBound
