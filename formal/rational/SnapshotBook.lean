import SnapshotPage

/-! A parsed opening contains only transmitted columns at the drawn indices.
The full tables for extraction are reconstructed from the log, never taken
from a message. All openings use the actual (root, v₁, v₂) as their index. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Snapshot
open Journal Joint Compose Merkle Numeric Wire
set_option maxHeartbeats 2600000
set_option maxRecDepth 6600

abbrev Commit (K : Type) := Digest × K × K

structure Packet (B F K : Type) [Field B] [Field K] (l c : Bool) where
  commitment : Commit K
  tailRoot : Digest
  form : Form K
  sample : Sample K
  coins : Draws B c
  reply : FirstPolynomial B c
  draw : Test l
  η : Weight K l
  early : Rounds K 9
  h : K[X]
  low : h.natDegree < 32
  ζ : K
  L : Fin 96 → K[X]
  g : K[X]
  lateDraw : Back c
  late : Rounds K 5
  heads : Fin (headDraws l) → HeadColumn F
  tails : Fin (tailDraws c) → TailColumn B

variable {I H R O B F K : Type} {A : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} {p : Program A H R}
variable [Field B] [Field F] [Field K] {k l c : Bool}
variable (m : Machine spec p) (w : Tape A) (codec : Codec B F c)
variable (r : Packet B F K l c)

def sheet : Sheet B F K l c where
  page := headPage m w codec r.commitment.1 l
  form := r.form
  sample := r.sample
  first := ⟨tailPage m w codec r.tailRoot,r.coins,r.reply⟩
  draw := r.draw
  η := r.η
  early := r.early
  h := r.h
  low := r.low
  ζ := r.ζ
  L := r.L
  g := r.g
  lateDraw := r.lateDraw
  late := r.late

structure Auth : Prop where
  head : ∀ j, authenticated m w false r.commitment.1 (r.draw j).val codec.head (r.heads j)
  tail : ∀ j, authenticated m w true r.tailRoot (r.lateDraw j).val codec.tail (r.tails j)

theorem head_columns (ns : ∀ i, ¬ m.stop w i) (a : Auth m w codec r)
    (j : Fin (headDraws l)) :
    r.draw j ∈ (sheet m w codec r).page.present ∧
      (sheet m w codec r).page.column (r.draw j) = r.heads j :=
  (head_iff m w codec _ ns _ _).mpr (a.head j)

theorem tail_columns (ns : ∀ i, ¬ m.stop w i) (a : Auth m w codec r)
    (j : Fin (tailDraws c)) :
    r.lateDraw j ∈ (sheet m w codec r).first.page.domain ∧
      (fun n => (sheet m w codec r).first.page.U n (r.lateDraw j)) = r.tails j :=
  (tail_iff m w codec _ ns _ _).mpr (a.tail j)

variable (z : Digest → Pair K) (key : O → Stage → I) (packets : O → Packet B F K l c)

def book : Wire.Book B F K I O (Commit K) l c where
  page x := headPage m w codec x.1 l
  anchor x := z x.1
  values x := x.2
  root o := (packets o).commitment
  key := key
  opening o := sheet m w codec (packets o)
  admitted o := Auth m w codec (packets o)

theorem same_page {o o' : O}
    (h : (packets o).commitment.1 = (packets o').commitment.1) :
    ((book m w codec z key packets).opening o).page =
      ((book m w codec z key packets).opening o').page := by
  change headPage m w codec (packets o).commitment.1 l =
    headPage m w codec (packets o').commitment.1 l
  rw [h]

/-- Distinct attempted openings of the same tail root use the same freeze,
independently of their head roots and of their proposed randomizers. -/
theorem same_tail {o o' : O} (h : (packets o).tailRoot = (packets o').tailRoot) :
    ((book m w codec z key packets).opening o).first.page =
      ((book m w codec z key packets).opening o').first.page := by
  change tailPage m w codec (packets o).tailRoot = tailPage m w codec (packets o').tailRoot
  rw [h]

variable [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Wire.Layout K)

theorem candidate_eq (x : Commit K) :
    (trace d e (book m w codec z key packets) (m.stop w)).candidate x =
      owners d (headPage m w codec x.1 l) (z x.1) x.2 := rfl

end RationalSwitch.Snapshot
