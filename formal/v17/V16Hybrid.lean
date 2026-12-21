import V16Theorem
import V16RankCapped
import V16TailDigits

/-! Two physical row arrays, a single journal, and a single test
description per erased key. The program outputs the original list
of openings, even in the setup exception. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Hybrid
open V16Theorem
open DualRegister DualDocket V16Binding V16Parse V16Index
open HybridExperiment HybridOnline HybridTargetsFrame
open ProductAverage OnlineLoss
set_option maxRecDepth 26000
set_option maxHeartbeats 7500000
set_option genSizeOf false
set_option genInjectivity false

variable {J P S : Type} [DecidableEq J] [Fintype J]
    {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    {p t : ℕ} (M : FreshOrder.Machine Y S) (s : S) {D : GatePath.Codec P Y}
    (d : Index D p)
    {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p]

open V16RankComplete V16TailDigits

structure Messages (F K Ω : Type) [Field K] (t : ℕ) where
  streams : Ω → Streams K
  entries : Ω → List (Wire F K t)

section Arrays
variable {Ω : Type} [Fintype Ω] (l : Logs Spec Ω)
    (c : Config Spec F K p) (b : Blocks Ω) (a : Messages F K Ω t)

def decode := V16RankRead.input c (digits c) b a.streams a.entries (fun _ _ => [])

def timeout := V16RankRead.long c (digits c) b

theorem retained (w : Ω) :
    (out l (decode c b a) w).batch.entries.length = (a.entries w).length :=
  V16Parse.count _ _

variable [Nonempty Ω]

theorem raw :
    prob (setup l (decode c b a) (timeout c b)) < 1/2^169 + 1/2^255 :=
  V16RankCapped.charge (journal l) (decode c b a) (digits c) b
    (V16RankRead.fits c (digits c) b a.streams a.entries (fun _ _ => []))
    (fun _ h => h)

theorem reserve {exception : Ω → Prop}
    (bound : prob exception ≤ 13/2^160) :
    prob (setup l (decode c b a) (fun w => timeout c b w ∨ exception w)) ≤ 14/2^160 := by
  refine (V16Rank.combine (raw l c b a).le bound ?_).trans (by decide +kernel)
  rintro w ((ha|hb)|hc)
  · exact .inl (.inl ha)
  · exact .inr hb
  · exact .inl (.inr hc)

end Arrays

variable {Z R B : Type} [Fintype Z] [Nonempty Z] [Fintype R] [Fintype B]
    [Zero R] [Zero B] (E : Space Z t ≃ (∀ j, Y j)) (l : Logs Spec (Space Z t))
    (c : Config Spec F K p) (b : Blocks (Space Z t)) (a : Messages F K (Space Z t) t)

theorem full (counts : Counts l (gates M s d E l (decode c b a)))
    (f : HybridTargetsTape.Online l.m l.logs)
    (r : wires M s d E l (decode c b a) (timeout c b))
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hb : Fintype.card B = 2^256)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (program : PermProgram.Program (R × B) (Result c t))
    (graph : Space Z t → PermLog.Log R B)
    (cells : PermCells.Nodes mix (out l (decode c b a)) l.P graph ∅
      (PermBridge.strategy mix hr hb ht program) univ) :
    PermBridge.mass t program Result.bad < (843751/1000000)*t/WorkBudget.K :=
  V16Theorem.transfer M s d E l _ counts f r
    ((raw l c b a).le.trans (by decide +kernel)) mix hr hb h1 ht program graph cells

/-- Variant for deployments whose switch tables are certified only
outside separate setup exceptions, for example a list-score exception. -/
theorem extra (counts : Counts l (gates M s d E l (decode c b a)))
    (f : HybridTargetsTape.Online l.m l.logs)
    (exception : Space Z t → Prop)
    (r : wires M s d E l (decode c b a) (fun w => timeout c b w ∨ exception w))
    (bound : prob exception ≤ 13/2^160)
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hb : Fintype.card B = 2^256)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (program : PermProgram.Program (R × B) (Result c t))
    (graph : Space Z t → PermLog.Log R B)
    (cells : PermCells.Nodes mix (out l (decode c b a)) l.P graph ∅
      (PermBridge.strategy mix hr hb ht program) univ) :
    PermBridge.mass t program Result.bad < (843751/1000000)*t/WorkBudget.K :=
  V16Theorem.transfer M s d E l _ counts f r (reserve l c b a bound)
    mix hr hb h1 ht program graph cells

end CST2.V16Hybrid
