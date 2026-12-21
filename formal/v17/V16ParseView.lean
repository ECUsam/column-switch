import V16Parse
import HybridOnline

/-! Split off the chronological observations before manufacturing an audit.
The very same observations build both the output docket and the final
experiment view, including its specialization to the online tape. -/
open scoped Classical
noncomputable section
namespace CST2.V16Parse
open HybridExperiment HybridTargetsFrame HybridFreezePath HybridTargetsTape
open HybridTargets (State)
open HybridRawWire (Block)
open HybridFreeze (Log link)
open DualRegister DualJournal DualCharges
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

structure Logs (Spec Ω : Type) where
  iv : State
  queries : Ω → List Query
  m : Ω → ℕ
  logs : ∀ w, Log Spec Block State (m w)
  P : Ω → ℕ
  U : Ω → ℕ
  rows : ∀ w, HybridRawFreeze.Rows (format iv) (logs w).compress (queries w) (logs w).raw
  parse : ∀ w, HybridFreeze.Parsed (logs w)
  shape : ∀ w, Layout iv (logs w)
  label : ∀ w i, HybridRaw.First (format iv) ((logs w).raw i) → link ((logs w).frame i)

variable {Spec Ω X Y : Type} {p t : ℕ} (l : Logs Spec Ω)

def journal (w : Ω) : Journal Spec := ⟨l.iv, l.queries w, l.m w, l.logs w⟩

structure Counts [Fintype Ω] (g : Gates Ω p t .hybrid) : Prop where
  work : ∀ w, workCount g w = HybridRaw.D (format l.iv) (l.logs w).compress (l.queries w)
  keys : ∀ w, keyCount g w ≤ l.P w
  total : ∀ w, distinctCount (l.queries w) + l.P w + l.U w ≤ t
  regs : ∀ w s, (TreeCount.known (l.logs w).birth s (l.m w)).card ≤ keyCount g w + l.U w

structure Fresh (X : Type) (t : ℕ) where
  coord : ℕ → Ω ≃ X × State
  fresh : ∀ w i, HybridFreeze.output (l.logs w) i = (coord i.val w).2
  before : ∀ k, k < t → ∀ x u v,
    let f := fun w => HybridTargetsCost.padded
      (HybridFreezeCount.targets (l.logs w) (masks l.iv (l.logs w))) k
    f ((coord k).symm (x,u)) = f ((coord k).symm (x,v))

def asView [Fintype Ω] {g : Gates Ω p t .hybrid} (h : Counts l g)
    (f : Fresh l X t) : View Spec X g :=
  ⟨l.iv,l.queries,l.m,l.logs,l.P,l.U,f.coord,l.rows,l.parse,l.shape,l.label,
    h.work,h.keys,h.total,h.regs,f.fresh,f.before⟩

open HybridOnline

def asRun [Fintype Y] (l : Logs Spec (Space Y t)) {g : Gates (Space Y t) p t .hybrid}
    (h : Counts l g) (f : Online l.m l.logs) : Run Spec g :=
  ⟨l.iv,l.queries,l.m,l.logs,l.P,l.U,f,l.rows,l.parse,l.shape,l.label,
    h.work,h.keys,h.total,h.regs⟩

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p] {c : Config Spec F K p}

theorem alignedView [Fintype Ω] (x : Ω → Input c t)
    (a : Audit (fun w => output (journal l w) (x w)))
    (h : Counts l a.gates) (f : Fresh l X t) :
    DualSound.Aligned (asView l h f) :=
  aligned (journal l) x a (asView l h f) (fun _ => rfl)

theorem alignedRun [Fintype Y] (l : Logs Spec (Space Y t)) (x : Space Y t → Input c t)
    (a : Audit (fun w => output (journal l w) (x w)))
    (h : Counts l a.gates) (f : Online l.m l.logs) :
    DualSound.Aligned (view (asRun l h f)) :=
  aligned (journal l) x a (view (asRun l h f)) (fun _ => rfl)

end CST2.V16Parse

