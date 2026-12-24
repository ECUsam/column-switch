import JointSource
import JointProgram
import ComposeSum

/-!
Shared-compression freeze accounting for a labelled adaptive log. The parser
identifies one possible target per earlier non-work input, one per applicable
registration, and a set of start-state targets. No distinctness or independence
of the targets is needed. The parser itself is a deterministic interface,
including the rule that a triggering read is recorded before termination.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint
open Compose

variable {I X D H R : Type}

/-- At a fresh non-work compression the previous-input target can be a link,
an unused input state, an earlier final digest, or a selected child slot.
An irrelevant earlier input can be assigned any dummy value. -/
structure Frame (I X D : Type) [Fintype X] [Fintype D] where
  draw : Source X D
  before : Finset I
  target : I → D
  registered : Finset D
  starts : Finset D

namespace Frame
variable [Fintype X] [Fintype D] (f : Frame I X D)

def targets := f.before.image f.target ∪ f.registered ∪ f.starts

def Hit (d : D) : Prop :=
  (∃ j ∈ f.before, f.target j = d) ∨ d ∈ f.registered ∨ d ∈ f.starts

theorem mem {d : D} (h : f.Hit d) : d ∈ f.targets := by
  simpa only [targets, mem_union, mem_image, or_assoc, Hit] using h

theorem count {B : ℚ} (hb : (f.starts.card : ℚ) ≤ B) :
    (f.targets.card : ℚ) ≤ (f.before.card : ℚ) + f.registered.card + B := by
  have h : f.targets.card ≤ f.before.card + f.registered.card + f.starts.card := by
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) _)
  exact (Nat.cast_le.mpr h : (f.targets.card : ℚ) ≤ _).trans (by
    rw [Nat.cast_add, Nat.cast_add]
    exact add_le_add_right hb _)

end Frame

variable [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)] [Fintype D]

/-- A state before the first read need only expose the relevant local frame.
Work finals and unrelated stream coordinates return none. -/
structure Parser (A : I → Type) [∀ i, Fintype (A i)] (D H R : Type) [Fintype D] where
  program : Program A H R
  parse : ∀ i, H → Option (Frame I (A i) D)

namespace Parser
variable (p : Parser A D H R)

def frame (w : Tape A) (i : I) := (p.program.first w i).bind (p.parse i)

theorem stable (w : Tape A) (i : I) (a : A i) :
    p.frame (Function.update w i a) i = p.frame w i := by
  rw [frame, frame, Program.first_update]

variable {O C U M : Type} (s : Simulation A O C U M)

/-- A concrete compression log must justify this parser invariant. In
particular nothing from a future proof can determine the pre-read frame. -/
def Parses (B : ℚ) : Prop :=
  ∀ (w : Tape A) (i : I),
    match p.frame w i with
    | none => i ∉ (s.log w).raw ∧ ¬ (s.run w).stop i
    | some f =>
        i ∈ (s.log w).raw ∧
        f.before ⊆ (s.log w).raw.filter (fun j => (s.log w).clock j < (s.log w).clock i) ∧
        f.registered.card ≤ (s.log w).prior i ∧ (f.starts.card : ℚ) ≤ B ∧
        ((s.run w).stop i → f.Hit (f.draw.read (w i)))

variable [∀ i, Nonempty (A i)]

/-- This is exactly the freeze field in Simulation.Oracle. The argument
averages over a full coordinate and includes the stopping answer. -/
theorem freeze {B : ℚ} (hd : Fintype.card D = 2^256) (h : p.Parses s B) :
    Fibre (fun w i => flag ((s.run w).stop i)) (fun w => (s.log w).tree B) := by
  intro w i
  let upd := Function.update w i
  have step (a : A i) := h (upd a) i
  cases eq : p.frame w i with
  | none =>
    apply sum_le_sum
    intro a _
    have ha := step a
    rw [show p.frame (upd a) i = none from (p.stable w i a).trans eq] at ha
    obtain ⟨hn, no⟩ := ha
    change flag ((s.run (upd a)).stop i) ≤ (s.log (upd a)).tree B i
    simp only [flag, no, ite_false, History.tree, History.onRead, ite_eq_right hn, le_refl]
  | some f =>
    have spec (a : A i) :
        i ∈ (s.log (upd a)).raw ∧
        f.before ⊆ (s.log (upd a)).raw.filter
          (fun j => (s.log (upd a)).clock j < (s.log (upd a)).clock i) ∧
        f.registered.card ≤ (s.log (upd a)).prior i ∧ (f.starts.card : ℚ) ≤ B ∧
        ((s.run (upd a)).stop i → f.Hit (f.draw.read a)) := by
      have ha := step a
      rw [show p.frame (upd a) i = some f from (p.stable w i a).trans eq] at ha
      simpa only [upd, Function.update_self] using ha
    let loss := fun a => flag ((s.run (upd a)).stop i)
    have dom (a : A i) : loss a ≤ if f.draw.read a ∈ f.targets then (1 : ℚ) else 0 := by
      by_cases ha : (s.run (upd a)).stop i
      · rw [ite_eq_left (f.mem ((spec a).2.2.2.2 ha))]
        exact flag_le_one _
      · simp only [loss, flag, ite_eq_right ha]
        split <;> norm_num
    have hc := f.count (spec (w i)).2.2.2.1
    refine (f.draw.hit f.targets loss hc zero_le_one dom).trans (sum_le_sum fun a _ => ?_)
    obtain ⟨raw, sub, prior, _, _⟩ := spec a
    rw [one_mul, hd, Nat.cast_pow, Nat.cast_ofNat]
    change _ ≤ (s.log (upd a)).tree B i
    rw [History.tree, History.onRead, ite_eq_left raw]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add_left
    apply add_le_add _ (Nat.cast_le.mpr prior)
    rw [History.earlier, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (card_le_card sub)

end Parser
end RationalSwitch.Joint
