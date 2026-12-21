import V16Binding

/-! The main reduction, with a separate charge for any exceptional
set on which a protocol table or its list certificate is unavailable. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Theorem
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
    [Algebra F K] [CharP F p] {c : Config Spec F K p}

section General
variable {Ω X : Type} [Fintype Ω] (E : Ω ≃ (∀ j, Y j))
    (l : Logs Spec Ω) (x : Ω → Input c t)

def out (w : Ω) : Result c t := output (journal l w) (x w)

def gates : Gates Ω p t .hybrid := (bill M s d t E (out l x)).gates

def wires (except : Ω → Prop) : Prop :=
  ∀ w, ¬ except w → ¬ (out l x w).code → Ready l.iv (l.logs w) →
    V16Binding.Bind M s d t E (out l x) w

def setup (except : Ω → Prop) (w : Ω) := except w ∨ (out l x w).code

theorem safe (v : View Spec X (gates M s d E l x))
    (same : ∀ w, journal l w = DualJournal.capture v w)
    (log : ∀ w, Ready v.iv (v.logs w) → Ready l.iv (l.logs w))
    {except : Ω → Prop} (r : wires M s d E l x except) :
    DualReady.Safe v (fun w => (out l x w).bad) (setup l x except) := by
  intro w no ready clear
  have hc : ¬ (out l x w).code := fun h => no (.inr h)
  exact V16Binding.clear M s d t E (out l x) v w (same w)
    (parsed (journal l w) (x w)) hc ready
    (r w (fun h => no (.inl h)) hc (log w ready)) clear

variable [Nonempty Ω] [Fintype X]

theorem matched (counts : Counts l (gates M s d E l x)) (f : Fresh l X t)
    {except : Ω → Prop} (r : wires M s d E l x except)
    (cost : prob (setup l x except) ≤ 14/2^160)
    (exec : Exec (Result c t) t 0) (used : Ω → ℕ)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (law : Matches exec (out l x) used)
    (alloc : ∀ w, used w ≤ l.P w) :
    realProb exec Result.bad < (843751/1000000)*t/WorkBudget.K :=
  DualReady.certified (S:=0) (asView l counts f) exec (out l x) used Result.bad _
    c.prime h1 ht (Nat.zero_le _) law alloc (cost.trans (by decide +kernel))
    (safe M s d E l x _ (fun _ => rfl) (fun _ => id) r)

end General

variable {Z R B : Type} [Fintype Z] [Nonempty Z] [Fintype R] [Fintype B]
    [Zero R] [Zero B] (E : Space Z t ≃ (∀ j, Y j)) (l : Logs Spec (Space Z t))
    (x : Space Z t → Input c t)

theorem transfer (counts : Counts l (gates M s d E l x))
    (f : HybridTargetsTape.Online l.m l.logs)
    {except : Space Z t → Prop} (r : wires M s d E l x except)
    (cost : prob (setup l x except) ≤ 14/2^160)
    (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hb : Fintype.card B = 2^256)
    (h1 : 1 ≤ t) (ht : t ≤ 2^128) (program : PermProgram.Program (R × B) (Result c t))
    (graph : Space Z t → PermLog.Log R B)
    (cells : PermCells.Nodes mix (out l x) l.P graph ∅
      (PermBridge.strategy mix hr hb ht program) univ) :
    PermBridge.mass t program Result.bad < (843751/1000000)*t/WorkBudget.K :=
  DualReady.full (asRun l counts f) mix hr hb ht program (out l x) graph cells
    Result.bad _ c.prime h1 cost
    (safe M s d E l x _ (fun _ => rfl) (fun _ => id) r)

end CST2.V16Theorem
