import V16Hybrid

/-! Upper bound with an explicit additive remainder. The exception
need not be small, decidable by the verifier, or an output event. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Loss
open V16Theorem V16Hybrid V16RankComplete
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

theorem additive (counts : Counts l (gates M s d E l (decode c b a)))
    (f : HybridTargetsTape.Online l.m l.logs)
    (exception : Space Z t → Prop)
    (r : wires M s d E l (decode c b a) (fun w => timeout c b w ∨ exception w))
    {q : ℚ} (bound : prob exception ≤ q)
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hb : Fintype.card B = 2^256)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (program : PermProgram.Program (R × B) (Result c t))
    (graph : Space Z t → PermLog.Log R B)
    (cells : PermCells.Nodes mix (out l (decode c b a)) l.P graph ∅
      (PermBridge.strategy mix hr hb ht program) univ) :
    PermBridge.mass t program Result.bad < (843751/1000000)*t/WorkBudget.K + q := by
  let v := view (asRun l counts f)
  let bad := fun w => (out l (decode c b a) w).bad
  let keep := fun w => bad w ∧ ¬ exception w
  have safe_all := V16Theorem.safe M s d E l (decode c b a) v (fun _ => rfl)
    (fun _ => id) r
  have safe : DualReady.Safe v keep (setup l (decode c b a) (timeout c b)) := by
    intro w no ready clear failed
    apply safe_all w _ ready clear failed.1
    rintro ((ha|he)|hc)
    · exact no (.inl ha)
    · exact failed.2 he
    · exact no (.inr hc)
  have estimate := DualReady.simulated (S:=0) v keep _ c.prime h1 ht (Nat.zero_le _)
    ((raw l c b a).le.trans (by decide +kernel)) safe
  have split : prob bad ≤ prob keep + q := by
    refine V16Rank.combine (A:=keep) le_rfl bound ?_
    intro w hw
    by_cases h : exception w
    · exact .inr h
    · exact .inl ⟨hw,h⟩
  rw [PermBridge.exact_mass mix hr hb ht program]
  have law := OnlineCells.realize (PermCells.certify cells)
  apply (OnlineLoss.transfer _ _ _ Result.bad law).trans_lt
  refine lt_of_le_of_lt (add_le_add split le_rfl) ?_
  rw [add_right_comm]
  exact add_lt_add_of_lt_of_le estimate le_rfl

end CST2.V16Loss
