import SnapshotPrinted
import SnapshotCheck

/-! The public version of the verifier and the extraction book.
Both consume only the observed log. Roots absent from the log yield empty
pages. A verification inspects the complete authentication paths but does
not decode unqueried columns. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Snapshot
open Journal Joint Compose Merkle Numeric Wire
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
variable {I H R O B F K : Type} {A V : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} {p : Program A H R}
variable [Field B] [Field F] [Field K] {k l c : Bool}
variable [∀ i, Nonempty (A i)]
variable (m : Machine spec p) (v : Visible spec V) (codec : Codec B F c)
variable (r : Packet B F K l c) (z : Digest → Pair K)
variable (key : O → Stage → I) (packets : O → Packet B F K l c)

def publicLookup (t : Bool) (d : Digest) (xs : List (Sigma V)) (pos : ℕ) :=
  (first m t d (xs.map Sigma.fst)).bind fun i =>
    let s := m.snapshot ((Visible.before i xs).map (fill v))
    if h : ∃ data, Opened m.compact t d s.past s.record pos data
    then some (Classical.choose h)
    else none

theorem publicLookup_eq (t : Bool) (d : Digest) (w : Tape A) :
    publicLookup m v t d (tracePrefix (fun j => v.read j (w j)) (calls p w)) =
      lookup m w t d := by
  have proj (vv : Tape V) (js : List I) : (tracePrefix vv js).map Sigma.fst = js := by
    simp [tracePrefix, Function.comp_def]
  funext pos
  unfold publicLookup lookup
  rw [proj]
  cases first m t d (calls p w) with
  | none => rfl
  | some i =>
    rw [Option.bind_some, Visible.before_trace, ← v.project_trace, public_replay]
    rfl

def publicAuthenticated {Y : Type} (t : Bool) (d : Digest) (pos : ℕ)
    (decode : List Merkle.Block → Option Y) (y : Y) (xs : List (Sigma V)) :=
  let s := m.snapshot (xs.map (fill v))
  (∃ u ∈ xs.map Sigma.fst, marked m t d u) ∧ ∃ data,
    Opened m.compact t d s.past s.record pos data ∧ decode data = some y

theorem publicAuthenticated_iff {Y : Type} (t : Bool) (d : Digest) (pos : ℕ)
    (decode : List Merkle.Block → Option Y) (y : Y) (w : Tape A) :
    publicAuthenticated m v t d pos decode y (tracePrefix (fun j => v.read j (w j)) (calls p w)) ↔
      authenticated m w t d pos decode y := by
  have proj (vv : Tape V) (js : List I) : (tracePrefix vv js).map Sigma.fst = js := by
    simp [tracePrefix, Function.comp_def]
  unfold publicAuthenticated
  rw [proj, ← v.project_trace, public_replay]
  have past : (m.snapshot (tracePrefix w (calls p w))).past = (Journal.log spec p w).raw := by
    unfold Machine.snapshot
    dsimp only [Machine.addresses]
    rw [prefix_keys]
    rfl
  dsimp only
  rw [past]
  rfl

def publicHead (d : Digest) (l : Bool) (xs : List (Sigma V)) : Page F l :=
  let read := fun j : Fin (headLen l) => (publicLookup m v false d xs j.val).bind codec.head
  ⟨univ.filter (fun j => (read j).isSome),fun j => (read j).getD 0⟩

def publicTail (d : Digest) (xs : List (Sigma V)) : TailPage B c :=
  let read := fun j : Fin (points c) => (publicLookup m v true d xs j.val).bind codec.tail
  ⟨codec.points,codec.distinct,fun n j => (read j).getD 0 n,
   univ.filter (fun j => (read j).isSome)⟩

def publicSheet (xs : List (Sigma V)) : Sheet B F K l c where
  page := publicHead m v codec r.commitment.1 l xs
  form := r.form
  sample := r.sample
  first := ⟨publicTail m v codec r.tailRoot xs,r.coins,r.reply⟩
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

def publicAuth (xs : List (Sigma V)) :=
  (∀ j, publicAuthenticated m v false r.commitment.1 (r.draw j).val codec.head (r.heads j) xs) ∧
  (∀ j, publicAuthenticated m v true r.tailRoot (r.lateDraw j).val codec.tail (r.tails j) xs)

omit [Field F] in
theorem publicAuth_iff (w : Tape A) :
    publicAuth m v codec r (tracePrefix (fun j => v.read j (w j)) (calls p w)) ↔
      Auth m w codec r := by
  simp only [publicAuth, publicAuthenticated_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun a => ⟨a.head,a.tail⟩⟩

omit [Field B] in
theorem publicHead_eq (d : Digest) (l : Bool) (w : Tape A) :
    publicHead m v codec d l (tracePrefix (fun j => v.read j (w j)) (calls p w)) =
      headPage m w codec d l := by
  unfold publicHead
  rw [publicLookup_eq]
  rfl

omit [Field F] in
theorem publicTail_eq (d : Digest) (w : Tape A) :
    publicTail m v codec d (tracePrefix (fun j => v.read j (w j)) (calls p w)) =
      tailPage m w codec d := by
  unfold publicTail
  rw [publicLookup_eq]
  rfl

theorem publicSheet_eq (w : Tape A) :
    publicSheet m v codec r (tracePrefix (fun j => v.read j (w j)) (calls p w)) =
      sheet m w codec r := by
  unfold publicSheet
  rw [publicHead_eq,publicTail_eq]
  rfl

def publicBook (xs : List (Sigma V)) : Wire.Book B F K I O (Commit K) l c where
  page x := publicHead m v codec x.1 l xs
  anchor x := z x.1
  values x := x.2
  root o := (packets o).commitment
  key := key
  opening o := publicSheet m v codec (packets o) xs
  admitted o := publicAuth m v codec (packets o) xs

theorem publicBook_eq (w : Tape A) :
    publicBook m v codec z key packets (tracePrefix (fun j => v.read j (w j)) (calls p w)) =
      book m w codec z key packets := by
  simp only [publicBook,book,publicHead_eq,publicSheet_eq,publicAuth_iff]

variable [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Wire.Layout K)

def publicAccepted (xs : List (Sigma V)) :=
  publicAuth m v codec r xs ∧
  r.form.z = z r.commitment.1 ∧
  front d r.form r.commitment.2 ∧
  linkage r e ∧ tailCheck codec r ∧ terminalCheck r d e

theorem publicAccepted_iff (w : Tape A) :
    publicAccepted m v codec r z d e (tracePrefix (fun j => v.read j (w j)) (calls p w)) ↔
      Accepted m w codec r z d e := by
  rw [publicAccepted,publicAuth_iff]
  constructor
  · rintro ⟨a,an,hf,hl,ht,hv⟩
    exact ⟨a,an,hf,hl,ht,hv⟩
  · intro h
    exact ⟨h.verified,h.anchor,h.checked,h.link,h.tail,h.endCheck⟩

end RationalSwitch.Snapshot
