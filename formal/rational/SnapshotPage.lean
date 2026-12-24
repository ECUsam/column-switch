import SnapshotRoot
import WireTrace

/-! The two partial tables of the extraction experiment. Presence requires a
complete path and successful canonical decoding. The value used off-domain
is zero and is never counted. The codec and tail points are public inputs. -/
open Finset CST2.Tensor
open scoped Classical
noncomputable section
namespace RationalSwitch.Snapshot
open Journal Joint Compose Merkle Numeric Wire
variable {I H R : Type} {A : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} {p : Program A H R}
variable (m : Machine spec p) (w : Tape A)
variable {B F K Y : Type} {l c : Bool}

abbrev HeadColumn (F : Type) := Word Bool 5 → F
abbrev TailColumn (B : Type) := Fin 96 → B

structure Codec (B F : Type) (c : Bool) where
  head : List Block → Option (HeadColumn F)
  tail : List Block → Option (TailColumn B)
  points : Fin (Numeric.points c) → B
  distinct : Function.Injective points

/-- The predicate reads the complete log and asks for *some* registration.
Neither the time of first registration nor a page witness is supplied. -/
def authenticated (t : Bool) (d : Digest) (pos : ℕ)
    (decode : List Block → Option Y) (y : Y) :=
  (∃ u, m.registered w u t d) ∧ ∃ data,
    Opened m.compact t d (Journal.log spec p w).raw (m.entry w) pos data ∧ decode data = some y

theorem decoded_exact (ns : ∀ i, ¬ m.stop w i) (t : Bool) (d : Digest)
    (pos : ℕ) (decode : List Block → Option Y) (y : Y) :
    (lookup m w t d pos).bind decode = some y ↔ authenticated m w t d pos decode y := by
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨xs,got,ok⟩
    obtain ⟨reg,path⟩ := lookup_path m got
    exact ⟨reg,xs,path,ok⟩
  · rintro ⟨⟨u,reg⟩,xs,path,ok⟩
    exact ⟨xs,lookup_exact m ns reg path,ok⟩

variable (codec : Codec B F c) (d : Digest)

def headPage [Zero F] (l : Bool) : Page F l :=
  let read := fun j : Fin (headLen l) => (lookup m w false d j.val).bind codec.head
  ⟨univ.filter (fun j => (read j).isSome),fun j => (read j).getD 0⟩

def tailPage [Zero B] : TailPage B c :=
  let read := fun j : Fin (points c) => (lookup m w true d j.val).bind codec.tail
  ⟨codec.points,codec.distinct,fun k j => (read j).getD 0 k,
   univ.filter (fun j => (read j).isSome)⟩

theorem head_iff [Zero F] (ns : ∀ i, ¬ m.stop w i) (j : Fin (headLen l)) (y : HeadColumn F) :
    j ∈ (headPage m w codec d l).present ∧ (headPage m w codec d l).column j = y ↔
      authenticated m w false d j.val codec.head y := by
  rw [← decoded_exact m w ns]
  unfold headPage
  cases h : (lookup m w false d j.val).bind codec.head <;> simp [h]

theorem tail_iff [Zero B] (ns : ∀ i, ¬ m.stop w i) (j : Fin (points c)) (y : TailColumn B) :
    j ∈ (tailPage m w codec d).domain ∧ (fun k => (tailPage m w codec d).U k j) = y ↔
      authenticated m w true d j.val codec.tail y := by
  rw [← decoded_exact m w ns]
  unfold tailPage
  cases h : (lookup m w true d j.val).bind codec.tail <;> simp [h]

theorem head_update [Zero F] {i u : I}
    (hu : u = i ∨ u ∈ earlier (calls p w) i) (reg : m.registered w u false d)
    (a : A i) (l : Bool) :
    headPage m (Function.update w i a) codec d l = headPage m w codec d l := by
  unfold headPage
  rw [lookup_update m hu reg a]

theorem tail_update [Zero B] {i u : I}
    (hu : u = i ∨ u ∈ earlier (calls p w) i) (reg : m.registered w u true d)
    (a : A i) :
    tailPage m (Function.update w i a) codec d = tailPage m w codec d := by
  unfold tailPage
  rw [lookup_update m hu reg a]

end RationalSwitch.Snapshot
