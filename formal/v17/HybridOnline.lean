import Hybrid
import HybridTargetsTape
import PermBridge

/-!
Specialization to an online non-work-final tape and a bidirectional
permutation program. The flag and permutation graph are read from the
same simulated cells as the compression history. The result is conditional
on that realization, the gate log, code generation and the algebraic
extraction implication in Hybrid.SoundOff.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridOnline
open HybridExperiment
open HybridTargets (State)
open HybridTargetsFrame HybridTargetsTape HybridFreeze
open HybridRawWire (Block)
open OnlineLoss TreeMachine HybridLocal ProductAverage
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500

variable {Y Spec W : Type} [Fintype Y] {p t : ℕ} {r : Profile}

abbrev Space (Y : Type) (t : ℕ) := Tape Y State t

/-- Inputs before any estimate of a probability. In particular no forbidden
set, collision bound, or joint extraction bound occurs in this record. -/
structure Run (Spec : Type) (g : Gates (Space Y t) p t r) where
  iv : State
  queries : Space Y t → List Query
  m : Space Y t → ℕ
  logs : ∀ w, Log Spec Block State (m w)
  P : Space Y t → ℕ
  U : Space Y t → ℕ
  online : Online m logs
  rows : ∀ w, HybridRawFreeze.Rows (format iv) (logs w).compress (queries w) (logs w).raw
  parse : ∀ w, Parsed (logs w)
  shape : ∀ w, Layout iv (logs w)
  label : ∀ w i, HybridRaw.First (format iv) ((logs w).raw i) → link ((logs w).frame i)
  work : ∀ w, workCount g w = HybridRaw.D (format iv) (logs w).compress (queries w)
  keys : ∀ w, keyCount g w ≤ P w
  total : ∀ w, distinctCount (queries w) + P w + U w ≤ t
  regs : ∀ w s, (TreeCount.known (logs w).birth s (m w)).card ≤ keyCount g w + U w

variable {g : Gates (Space Y t) p t r} (run : Run Spec g)

def view : View Spec (Other Y State t) g where
  iv := run.iv
  queries := run.queries
  m := run.m
  logs := run.logs
  P := run.P
  U := run.U
  coord := swapAt
  rows := run.rows
  parse := run.parse
  shape := run.shape
  label := run.label
  work := run.work
  keys := run.keys
  total := run.total
  regs := run.regs
  fresh := answers run.online
  before := predictable run.online run.shape

variable {R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  (mix : R → R ≃ R) (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
  (ht : t ≤ 2^128) (program : PermProgram.Program (R × D) W)

/-- Fully charged setup. The left side averages over actual permutations.
The model branch is specified by per-node cell splits, not an assumption
about the distance between the two terminal distributions. -/
theorem full [Nonempty Y] (out : Space Y t → W)
    (graph : Space Y t → PermLog.Log R D)
    (cells : PermCells.Nodes mix out run.P graph ∅
      (PermBridge.strategy mix hr hd ht program) univ)
    (bad : W → Prop) (setup : Space Y t → Prop)
    (hp : p = 2013265921 ∨ p = 2130706433) (h1 : 1 ≤ t)
    (hsetup : prob setup ≤ 14/2^160)
    (safe : Hybrid.SoundOff (view run) (fun w => bad (out w)) setup) :
    PermBridge.mass t program bad < (843751/1000000)*t/WorkBudget.K := by
  rw [PermBridge.exact_mass mix hr hd ht program]
  have matched := OnlineCells.realize (PermCells.certify cells)
  exact Hybrid.certified (S:=0) (view run) _ out run.P bad setup hp h1 ht
    (Nat.zero_le _) matched (fun _ => le_rfl)
    (hsetup.trans (by decide +kernel)) safe

end CST2.HybridOnline
