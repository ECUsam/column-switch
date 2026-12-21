import V16Connect
import V16Sharing

/-! Parsed Hybrid with physical setup and canonical switches. The
first theorem displays every unpriced list event in its conclusion.
The second places an explicit certificate on their total. The last
variant also allows online setup calls in a matched simulation. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Final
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
    (d : Index D p)
    {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p]

variable {Z R B : Type} [Fintype Z] [Nonempty Z] [Fintype R] [Fintype B]
    [Zero R] [Zero B] (E : Space Z t ≃ (∀ j, Y j)) (l : Logs Spec (Space Z t))
    (c : Config Spec F K p) (b : Blocks (Space Z t)) (a : Messages F K (Space Z t) t)
    (counts : Counts l (gates M s d E l (decode c b a)))
    (f : HybridTargetsTape.Online l.m l.logs)
    (r : connections M s d E l c b a)

include counts f r

theorem residual
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hb : Fintype.card B = 2^256)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (program : PermProgram.Program (R × B) (Result c t))
    (graph : Space Z t → PermLog.Log R B)
    (cells : PermCells.Nodes mix (out l (decode c b a)) l.P graph ∅
      (PermBridge.strategy mix hr hb ht program) univ) :
    PermBridge.mass t program Result.bad <
      (843751/1000000)*t/WorkBudget.K + V16ListWords.cost F p :=
  V16Loss.additive M s d E l c b a counts f
    (V16ListWords.exception c.prime (digits c) b)
    (connected M s d E l c b a counts f r)
    (V16ListWords.charge c.prime (digits c) b) mix hr hb h1 ht program graph cells

theorem paper (scores : V16ListWords.cost F p ≤ 13/2^160)
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hb : Fintype.card B = 2^256)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (program : PermProgram.Program (R × B) (Result c t))
    (graph : Space Z t → PermLog.Log R B)
    (cells : PermCells.Nodes mix (out l (decode c b a)) l.P graph ∅
      (PermBridge.strategy mix hr hb ht program) univ) :
    PermBridge.mass t program Result.bad < (843751/1000000)*t/WorkBudget.K :=
  V16Hybrid.extra M s d E l c b a counts f
    (V16ListWords.exception c.prime (digits c) b)
    (connected M s d E l c b a counts f r)
    ((V16ListWords.charge c.prime (digits c) b).trans scores)
    mix hr hb h1 ht program graph cells

open HybridBudget

theorem indexed (scores : V16ListWords.cost F p ≤ 13/2^160)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128)
    (exec : Exec (Result c t) (t+reserve) 0) (used : Space Z t → ℕ)
    (law : Matches exec (out l (decode c b a)) used)
    (alloc : ∀ w, used w ≤ l.P w + reserve) :
    realProb exec Result.bad < (843751/1000000)*t/WorkBudget.K := by
  let v := view (asRun l counts f)
  have ok := connected M s d E l c b a counts f r
  have safe := V16Theorem.safe M s d E l (decode c b a) v (fun _ => rfl) (fun _ => id) ok
  have price := V16Hybrid.reserve l c b a
    ((V16ListWords.charge c.prime (digits c) b).trans scores)
  exact DualReady.certified (S:=reserve) v exec (out l (decode c b a)) used Result.bad _
    c.prime h1 ht le_rfl law alloc (price.trans (by decide +kernel)) safe

end CST2.V16Final
