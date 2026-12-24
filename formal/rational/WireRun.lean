import WireReads
import WirePolicy
import JournalCut

/-! Deterministic interface between the two interpreters. It identifies
physical permutation calls and the fields of the decoded openings. It
does not supply any tail event, history law, round implication or replay. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

variable {H R : Type} {A : I → Type} [DecidableEq I]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (spec : Journal.Layout A) (p : Joint.Program A H R)

variable {Z : Type} (view : Tape A ≃ Z × Prefix.Coins)
    (policy : Z → Prefix.Policy I (Book B F K I O C l c))
    (m : Merkle.Machine spec p) (decode : Decoder A B F K k l c)

def experiment := simulation d e spec p (booksAt view policy m.stop) m.stop

structure Corresponds : Prop where
  order : ∀ w, (play view policy w).2 = Prefix.freshList spec p w
  opening : ∀ w, (¬ ∃ i, m.stop w i) → ∀ o, (play view policy w).1.admitted o →
    Registered d e spec p decode w ((play view policy w).1.opening o)
      ((play view policy w).1.key o)

theorem logged (h : Corresponds d e spec p view policy m decode) :
    Logged d e spec p decode (booksAt view policy m.stop) := by
  intro w o
  by_cases bad : ∃ i, m.stop w i
  · simp [booksAt, stoppedBook, bad]
  · rw [booksAt, stoppedBook, ite_eq_right bad]
    exact h.opening w bad o

variable [Fintype Z]

def common (h : Corresponds d e spec p view policy m decode) :
    Prefix.Instance (experiment d e spec p view policy m) (real d e policy) where
  shared := Z
  finite := inferInstance
  trueView := Equiv.refl _
  simView := view
  policy z := mapLeaves (output d e) (policy z)
  trueRun x := (map_real (output d e) x.1 (policy x.2)).symm
  simRun w := by
    rw [map_sim]
    exact matchOutput d e view policy m.stop w
  record w := by
    rw [map_sim]
    change Prefix.Fits (Journal.log spec p w) 0 (play view policy w).2
    rw [h.order]
    exact Prefix.fits_journal spec p w

end RationalSwitch.Wire

