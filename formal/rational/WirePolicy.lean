import WireSlot
import PrefixJournal

/-! The real experiment evaluates a single adaptive policy against a
uniform permutation. Its possible leaves are opening books, not arbitrary
bad-event flags. The simulator uses that very same policy and refines
the book only on a parsing stop. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

variable {Y Z : Type}

def mapLeaves (f : Y → Z) : Prefix.Policy I Y → Prefix.Policy I Z
  | .done y => .done (f y)
  | .ask i b x next => .ask i b x (fun u => mapLeaves f (next u))

theorem map_real (f : Y → Z) (π : Prefix.World) (r : Prefix.Policy I Y) :
    Prefix.actual π (mapLeaves f r) = f (Prefix.actual π r) := by
  induction r with
  | done => rfl
  | ask i b x next ih => exact ih _

theorem map_sim (f : Y → Z) (v : Prefix.Coins) (g : Prefix.Graph) (r : Prefix.Policy I Y) :
    Prefix.simulate v g (mapLeaves f r) = Prod.map f id (Prefix.simulate v g r) := by
  induction r generalizing g with
  | done => rfl
  | ask i b x next ih =>
    simp only [mapLeaves, Prefix.simulate]
    split <;> simp only [ih]
    rfl

variable {A : I → Type} (view : Tape A ≃ Z × Prefix.Coins)
    (policy : Z → Prefix.Policy I (Book B F K I O C l c))

def output (b : Book B F K I O C l c) := (trace d e b (fun _ => False)).toTranscript

def real (x : Prefix.World × Z) := output d e (Prefix.actual x.1 (policy x.2))

def play (w : Tape A) := Prefix.simulate (view w).2 [] (policy (view w).1)

def stoppedBook (b : Book B F K I O C l c) (risk : I → Prop) :=
  if ∃ i, risk i then { b with admitted := fun _ => False } else b

def booksAt (stop : Tape A → I → Prop) (w : Tape A) := stoppedBook (play view policy w).1 (stop w)

theorem matchOutput (stop : Tape A → I → Prop) (w : Tape A) :
    let r := trace d e (booksAt view policy stop w) (stop w)
    r.stopped ∨ output d e (play view policy w).1 = r.toTranscript := by
  by_cases bad : ∃ i, stop w i
  · exact Or.inl bad
  · right
    rw [booksAt, stoppedBook, ite_eq_right bad]
    rfl

end RationalSwitch.Wire

