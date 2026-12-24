import PaperLog
import DeferredBound

/-! A pointwise equality of transcripts on a clean simulated path. It
preserves the actual commitment index, all successful openings, the
candidate relation, deterministic readout and claimed evaluation. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace RationalSwitch.Paper
open Compose Wire Wire.Deferred Snapshot
set_option maxHeartbeats 4800000
set_option maxRecDepth 8200
set_option exponentiation.threshold 2048

variable {B F K I O : Type} [Field B] [Field F] [Field K] {k l c : Bool}
variable {A : I → Type} [DecidableEq I]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {H R : Type} {spec : Journal.Layout A} {p : Joint.Program A H R}
  (m : Merkle.Machine spec p) (pack : Stream.Packing B K k) (n : ℕ)
  (a : Addresses B F K I l c)
  (v : Visible spec (Stream.Answers B K k l c n a.route))
  (codec : Codec B F c)
  (b : Batch B F K I O l c)
variable [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
    (d : HeadCode F K k l) (e : Layout K)

def transcript (xs : List (Sigma (Stream.Answers B K k l c n a.route)))
    (u : Batch B F K I O l c) : Transcript O (Commit K) (Matrix F) (Message K) :=
  let r := output d e (publicBook m v codec u.z u.key u.packets xs)
  { r with accepted := fun o => publicAccepted m v codec (u.packets o) u.z d e xs ∧
      Parsed m pack n a v codec u xs o }

omit [∀ i, Fintype (A i)] in
theorem accepts (w : Tape A) (ns : ∀ i, ¬ m.stop w i) (o : O) :
    (transcript m pack n a v codec d e (log v p w) b).accepted o ↔
      Wire.Accept d e (frozen m pack n a v codec b w) o := by
  change publicAccepted _ _ _ _ _ _ _ _ ∧ _ ↔ _
  unfold log
  rw [publicAccepted_iff, accepted_iff m w codec b.z d e b.key b.packets ns o]
  constructor
  · rintro ⟨h,ps⟩
    exact ⟨⟨h.admitRaw,ps⟩,h.table,h.anchor,h.checked,h.opened,h.link,h.tail,h.endCheck⟩
  · intro h
    exact ⟨⟨h.admitRaw.1,h.table,h.anchor,h.checked,h.opened,h.link,h.tail,h.endCheck⟩,
      h.admitRaw.2⟩

omit [∀ i, Fintype (A i)] in
theorem same (w : Tape A) (ns : ∀ i, ¬ m.stop w i) :
    transcript m pack n a v codec d e (log v p w) b =
      output d e (frozen m pack n a v codec b w) := by
  have h := funext fun o => propext (accepts m pack n a v codec b d e w ns o)
  unfold transcript log
  rw [publicBook_eq]
  exact congrArg (fun ac => {output d e (book m w codec b.z b.key b.packets)
    with accepted := ac}) h

end RationalSwitch.Paper
