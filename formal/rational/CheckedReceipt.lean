import CheckedRead

/-! Check both references of a receipt against observed answers.
Guessing an unopened reference never substitutes for seeing that value.
The two lookups cover the full log, including reads after the post. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Visible
variable {I H R : Type} {A V : I → Type} {spec : Journal.Layout A}
    [DecidableEq I] (v : Visible spec V)

def recorded (xs : List (Sigma V)) (i : I) (d : Digest) :=
  ∃ a, answer i xs = some a ∧ v.word i a = d

def ticket (xs : List (Sigma V)) (i : I) (b : Bool) :=
  ∃ g c u d, spec.code i = .post g c u d ∧ spec.code g = .gate b ∧
    v.recorded xs g c ∧ v.recorded xs (spec.work c u) d ∧ spec.low d < cut b

def permit (xs : List (Sigma V)) (i : I) : Stage → Prop
  | .head => v.ticket xs i false
  | .tail => v.ticket xs i true
  | _ => True

/-- The references of a committed receipt have actually been queried. -/
def consulted (spec : Journal.Layout A) (l : List I) (i : I) :=
  ∀ g c u d, spec.code i = .post g c u d → g ∈ l ∧ spec.work c u ∈ l

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (p : Joint.Program A H R) (w : Tape A) (i : I)

theorem recorded_iff (l : List I) (d : Digest) :
    v.recorded (Merkle.tracePrefix (fun j => v.read j (w j)) l) i d ↔
      i ∈ l ∧ (spec.draw i).read (w i) = d := by
  constructor
  · rintro ⟨a, ha, hd⟩
    obtain ⟨hi,rfl⟩ := (found_trace _ _ _ _).mp ha
    exact ⟨hi,(v.correct i (w i)).symm.trans hd⟩
  · rintro ⟨hi,hd⟩
    exact ⟨_,(found_trace _ _ _ _).mpr ⟨hi,rfl⟩,(v.correct i (w i)).trans hd⟩

theorem ticket_iff (b : Bool) (hi : i ∈ Journal.calls p w) :
    v.ticket (Merkle.tracePrefix (fun j => v.read j (w j)) (Journal.calls p w)) i b ↔
      Journal.Receipt spec p w i b ∧ consulted spec (Journal.calls p w) i := by
  simp only [ticket, recorded_iff]
  constructor
  · rintro ⟨g,c,u,d,hg,key,⟨gg,hc⟩,⟨ww,hd⟩,ok⟩
    refine ⟨⟨hi,g,c,u,d,hg,key,hc,hd,ok⟩,?_⟩
    intro g' c' u' d' hg'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Journal.Code.post.inj (hg.symm.trans hg')
    exact ⟨gg,ww⟩
  · rintro ⟨⟨_,g,c,u,d,hg,key,hc,hd,ok⟩,refs⟩
    exact ⟨g,c,u,d,hg,key,⟨(refs g c u d hg).1,hc⟩,⟨(refs g c u d hg).2,hd⟩,ok⟩

def references (spec : Journal.Layout A) (l : List I) (i : I) : Stage → Prop
  | .head | .tail => consulted spec l i
  | _ => True

theorem permit_iff (st : Stage) (hi : i ∈ Journal.calls p w) :
    v.permit (Merkle.tracePrefix (fun j => v.read j (w j)) (Journal.calls p w)) i st ↔
    work spec p w i st ∧ references spec (Journal.calls p w) i st := by
  cases st <;> simp only [work,permit,references,ticket_iff v p w i _ hi,and_true]

end Visible
end RationalSwitch.Wire

