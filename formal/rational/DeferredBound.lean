import DeferredFibre

/-! Refinement at the common-history boundary. The public side can
work directly with sampled columns. Equality is required only before
the parser stop and is used inside the existing probability ledger. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Wire.Deferred
open Compose
set_option maxHeartbeats 3400000
set_option maxRecDepth 7200
set_option exponentiation.threshold 2048
variable {B F K I O C Y : Type} [Field B] [Field K] {k l c : Bool}

open Clock Numeric
open scoped RationalSwitch.Clock.Bank
variable [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
    (d : HeadCode F K k l) (e : Layout K)
    {R : Type} {A S V : I → Type} {spec : Journal.Layout A} [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (ch : Clock.Channels spec S V) (t : ℚ)
    (q : Clock.Plan V R) (m : Merkle.Machine spec (Clock.journal ch t q))
    (pub : List (Sigma V) → R → Transcript O C (Matrix F) (Message K))
    (ledger : Tape A → Book B F K I O C l c)

def live (w : Tape A) := stoppedBook (ledger w) (m.stop w)

def source (x : Prefix.World × Tape S) :=
  Prefix.actual x.1 (Clock.publicRun ch t x.2 pub q (Clock.start I) [])

def agreeOnLog : Prop := ∀ w, (∀ i, ¬ m.stop w i) →
    pub (Clock.visibleLog ch t w q) ((Clock.journal ch t q).run w) = output d e (ledger w)

variable [Fintype I] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

def together (hi : t ≤ 2^128) (ok : agreeOnLog d e ch t q m pub ledger) :
    Prefix.Instance
      (simulation d e spec (Clock.journal ch t q) (live ch t q m ledger) m.stop)
      (fun x : Prefix.World × Clock.Shared S => source ch t q pub (x.1,x.2.1)) where
  shared := Clock.Shared S
  finite := inferInstance
  trueView := Equiv.refl _
  simView := Clock.split ch t q
  policy := Clock.strategy ch t pub q
  trueRun _ := rfl
  simRun w := by
    by_cases h : ∃ i, m.stop w i
    · exact Or.inl h
    right
    change (Prefix.simulate _ _ _).1 = output d e (live ch t q m ledger w)
    rw [Clock.result ch t w pub q hi,live,stoppedBook,ite_eq_right h]
    exact ok w (not_exists.mp h)
  record w := by
    change Prefix.Fits (Journal.log spec (Clock.journal ch t q) w) 0
      (Prefix.simulate _ _ _).2
    rw [Clock.order ch t w pub q hi]
    exact Prefix.fits_journal _ _ _

variable [Fintype B] (f : Format V B F K k l c)

theorem bound (lo : 1 ≤ t) (hi : t ≤ 2^128)
    (hb : (Fintype.card B : ℚ) = prime k) (hc : m.compact = c)
    (ok : agreeOnLog d e ch t q m pub ledger)
    (done : ∀ w, (∀ i, ¬ m.stop w i) → ∀ o, (ledger w).admitted o →
      Published ch.vis f (Clock.visibleLog ch t w q) ((ledger w).opening o) ((ledger w).key o)) :
    (∑ x, flag (source ch t q pub x).Bad) / Fintype.card (Prefix.World × Tape S)
      < 522 / 1000 * t / 2^128 := by
  rw [← Clock.erase (I → Prefix.Seed) (fun x => flag (source ch t q pub x).Bad)]
  let p := Clock.journal ch t q
  let b := live ch t q m ledger
  have complete : Complete ch.vis f p b := by
    intro w o
    by_cases bad : ∃ i, m.stop w i
    · simp [b,live,stoppedBook,bad]
    · unfold b live
      rw [stoppedBook,ite_eq_right bad]
      exact done w (not_exists.mp bad) o
  have ht : 0 ≤ t := le_trans zero_le_one lo
  have hv := Journal.stopped_valid spec t q.current (Clock.physical ch t q (Clock.start I)) ht
  have exec : Execution k l c (simulation d e spec p b m.stop)
      (fun x : Prefix.World × Clock.Shared S => source ch t q pub (x.1,x.2.1)) t m.parser := by
    refine ⟨hv, fun w _ => checks d e (b w) (m.stop w), ?_,
      Journal.stopped_gates spec t q.current _ ht, ?_, ?_⟩
    · exact m.parses (simulation d e spec p b m.stop) c hc (fun _ => rfl) (fun _ _ => Iff.rfl)
    · exact evidence d e ch.vis f p b m.stop hb complete
    · exact (together d e ch t q m pub ledger hi ok).replay hv hi
  exact extraction lo hi exec

end RationalSwitch.Wire.Deferred
