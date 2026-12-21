import V17Final
import V17Setup
import V17Register

/-! Entry points with a typed first-read table. All tests are
generated from protocol data. Source identifies those data on
the execution and is an explicit obligation of an implementation. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Frozen
open V16Concrete
open V16Theorem V16Hybrid V16RankComplete V16TailDigits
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
    {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p]

variable {Z R B : Type} [Fintype Z] [Nonempty Z] [Fintype R] [Fintype B]
    [Zero R] [Zero B] (E : Space Z t ≃ (∀ j, Y j)) (l : Logs Spec (Space Z t))
    (c : Config Spec F K p) (b : Blocks (Space Z t)) (a : Messages F K (Space Z t) t)
    (r : V17Register.Table D p F K S)
    (counts : Counts l (gates M s (V17Register.index M s r t) E l (decode c b a)))
    (f : HybridTargetsTape.Online l.m l.logs)
    (origin : V17Register.Source M s r E l c b a)

include counts f origin

theorem paper
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hb : Fintype.card B = 2^256)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (program : PermProgram.Program (R × B) (Result c t))
    (graph : Space Z t → PermLog.Log R B)
    (cells : PermCells.Nodes mix (out l (decode c b a)) l.P graph ∅
      (PermBridge.strategy mix hr hb ht program) univ) :
    PermBridge.mass t program Result.bad < (843751/1000000)*t/WorkBudget.K :=
  V17Final.paper M s (V17Register.index M s r t) E l c b a counts f
    (V17Register.connections M s r E l c b a origin)
    mix hr hb h1 ht program graph cells

open HybridBudget

theorem indexed
    (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (exec : Exec (Result c t) (t+reserve) 0) (used : Space Z t → ℕ)
    (law : Matches exec (out l (decode c b a)) used)
    (alloc : ∀ w, used w ≤ l.P w + reserve) :
    realProb exec Result.bad < (843751/1000000)*t/WorkBudget.K :=
  V17Final.indexed M s (V17Register.index M s r t) E l c b a counts f
    (V17Register.connections M s r E l c b a origin)
    h1 ht exec used law alloc

end CST2.V17Frozen
