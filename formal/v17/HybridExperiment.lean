import HybridCharge
import HybridRawFreeze
import HybridTargetsFrame
import HybridFreezePath
import StreamUnion

/-!
A common finite experiment. Non-final-work rows in the parsed tree history
are a chronological projection of the raw compression log. The work counter
and the gate log are synchronized even on stopped paths. This interface is
for one fixed profile and seed, with no post-selection.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridExperiment
open HybridTargets (State)
open HybridRawWire (Block Work start endBlock mark)
open HybridFreeze HybridFreezePath HybridTargetsFrame
open HybridCharge HybridLocal WorkBudget ProductAverage
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

abbrev Query := State × Block

def distinctCount {S B : Type} (log : List (S × B)) := log.toFinset.card

def format (iv : State) : HybridRaw.Layout State Block where
  iv := iv
  pad := endBlock
  first := fun b => ∃ w, start w = b
  separate := by
    rintro ⟨w,he⟩
    have h := congrArg mark he
    simp only [start,endBlock,HybridRawWire.mark62] at h
    exact (by decide : ([0,0] : List (Fin 256)) ≠ [2,0]) h

abbrev Gates (Ω : Type) [Fintype Ω] (p t : ℕ) (r : Profile) :=
  GateCharge.Log Ω t (2^64) (2^256) (alpha p r) (beta p r) (xi p r)

variable {Ω X Spec : Type} [Fintype Ω] {p t : ℕ} {r : Profile}

def keyCount (g : Gates Ω p t r) (w : Ω) := (g.path w).keys.card
def workCount (g : Gates Ω p t r) (w : Ω) := (g.path w).work.card

structure View (Spec X : Type) (g : Gates Ω p t r) where
  iv : State
  queries : Ω → List Query
  m : Ω → ℕ
  logs : ∀ w, Log Spec Block State (m w)
  P : Ω → ℕ
  U : Ω → ℕ
  coord : ℕ → Ω ≃ X × State
  rows : ∀ w, HybridRawFreeze.Rows (format iv) (logs w).compress (queries w) (logs w).raw
  parse : ∀ w, Parsed (logs w)
  shape : ∀ w, Layout iv (logs w)
  label : ∀ w i, HybridRaw.First (format iv) ((logs w).raw i) → link ((logs w).frame i)
  work : ∀ w, workCount g w = HybridRaw.D (format iv) (logs w).compress (queries w)
  keys : ∀ w, keyCount g w ≤ P w
  total : ∀ w, distinctCount (queries w) + P w + U w ≤ t
  regs : ∀ w s, (TreeCount.known (logs w).birth s (m w)).card ≤ keyCount g w + U w
  fresh : ∀ w i, output (logs w) i = (coord i.val w).2
  before : ∀ k, k < t → ∀ x u v,
    let f := fun w => HybridTargetsCost.padded
      (HybridFreezeCount.targets (logs w) (masks iv (logs w))) k
    f ((coord k).symm (x,u)) = f ((coord k).symm (x,v))

variable {g : Gates Ω p t r} (v : View Spec X g)

theorem counts (w : Ω) :
    v.m w + workCount g w + v.P w + v.U w ≤ t ∧ workCount g w ≤ v.m w := by
  have eq := HybridRawFreeze.size (v.rows w)
  have sum := HybridRaw.count_raw (format v.iv) (v.logs w).compress (v.queries w)
  have le := HybridRaw.D_le_M (format v.iv) (v.logs w).compress (v.queries w)
  rw [eq, ← v.work w] at sum le
  exact ⟨by rw [sum]; exact v.total w, le⟩

def Snapshot (w : Ω) : Prop :=
  ∀ (blocks : Spec → ℕ) (s : Spec) (root : State) (route : List Bool) (bs : List Block),
    Auth (v.logs w) blocks s root route bs →
      frozen (v.logs w) blocks s root route = some bs

def Receipts (w : Ω) : Prop :=
  ∀ y ∈ HybridRaw.finals (format v.iv) (v.logs w).compress (v.queries w),
    ∃! u : Work, (v.iv, start u) ∈ v.queries w ∧
      HybridRawWire.arrival (v.queries w) (v.iv, start u) <
        HybridRawWire.arrival (v.queries w) y ∧
      ((v.logs w).compress (v.iv, start u),endBlock) = y

theorem replay (w : Ω) (ok : Ready v.iv (v.logs w)) :
    Snapshot v w ∧ Receipts v w := by
  refine ⟨fun _ _ _ _ _ a => freeze (v.parse w) ok.clean a, ?_⟩
  have hc := HybridRawFreeze.clear (v.rows w) (v.parse w) ok.clean (v.label w)
  intro y hy
  obtain ⟨x, ⟨hx,hf,ht,he⟩,hu⟩ := HybridRaw.unique_first _ _ hc hy
  obtain ⟨u,hw⟩ := hf.2
  have eq : (v.iv,start u) = x := Prod.ext hf.1.symm hw
  refine ⟨u, ?_, ?_⟩
  · change (v.iv, start u) ∈ v.queries w ∧ _ ∧
      HybridRaw.finish (format v.iv) (v.logs w).compress (v.iv, start u) = y
    rw [eq]
    exact ⟨hx,ht,he⟩
  · rintro u' ⟨hm,hl,hy'⟩
    have e := hu (v.iv,start u') ⟨hm,⟨rfl,u',rfl⟩,hl,hy'⟩
    exact HybridRawWire.start_inj (congrArg Prod.snd (e.trans eq.symm))

theorem tree_bound [Fintype X] :
    prob (fun w => ¬ Ready v.iv (v.logs w)) ≤
    (∑ w, HybridBudget.rawTree (v.m w) (keyCount g w) (v.U w)) / Fintype.card Ω := by
  have hm : ∀ w, v.m w ≤ t := by
    intro w
    have q := (counts v w).1
    omega
  have h := expected v.iv t v.m (keyCount g) v.U v.logs v.coord hm
    v.shape v.regs v.fresh v.before
  refine h.trans (le_of_eq (congrArg (fun z : ℚ => z / Fintype.card Ω) ?_))
  refine sum_congr rfl (fun w _ => ?_)
  simp only [HybridBudget.rawTree, tree, C, HybridBudget.starts,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem gate_bound [Nonempty Ω] (L : Gates Ω p t r) :
    prob (fun w => ∃ i, L.fail i w) ≤
      (∑ w, gate p r t (workCount L w) (keyCount L w)) / Fintype.card Ω := by
  let x := Classical.arbitrary Ω
  have h := GateCharge.bound L x
  rw [Filtration.avg_univ (fun w => alpha p r * (L.path w).work.card +
    (beta p r + xi p r * (1 + ((2^64:ℕ):ℚ) * t) / ((2^256:ℕ):ℚ)) *
      (L.path w).keys.card), show ((2^64:ℕ):ℚ) = H by decide +kernel,
      show ((2^256:ℕ):ℚ) = C by decide +kernel] at h
  rw [StreamUnion.prob_eq _ x]
  exact h

end CST2.HybridExperiment
