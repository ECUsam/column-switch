import JournalOrder
import Extraction
import Mathlib.Logic.Equiv.Fin.Basic

/-! Semantic addresses and actual first-read authorization. An addressed
compression first block (.start) and its final (.work) are separate. First
stream blocks are also permutation addresses. Later distinct permutation
edges have separate .perm addresses. No classifications of won work,
guessed receipts, or regularity are inputs to the journal. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Journal
open Compose
abbrev Nonce := Fin (2^64)

inductive Code (I : Type)
  | raw
  | start (c : Digest) (u : Nonce)
  | work (c : Digest) (u : Nonce)
  | perm
  | key
  | gate (tail : Bool)
  | post (g : I) (c : Digest) (u : Nonce) (d : Digest)
  | external

variable {I H R : Type} {A : I → Type}

def Code.isRaw : Code I → Prop
  | .raw | .start .. => True
  | _ => False

def Code.isKey : Code I → Prop
  | .key | .gate .. | .post .. => True
  | _ => False

def Code.isPerm (x : Code I) := x.isKey ∨ x = .perm

def Code.isGate : Code I → Prop
  | .gate .. => True
  | _ => False

def Code.isWork : Code I → Prop
  | .work .. => True
  | _ => False

structure Layout (A : I → Type) where
  code : I → Code I
  start : Digest → Nonce → I
  work : Digest → Nonce → I
  start_code : ∀ c u, code (start c u) = .start c u
  work_code : ∀ c u, code (work c u) = .work c u
  canonical : ∀ i j, (code i).isWork → code i = code j → i = j
  receipt : ∀ i j g c u d, code i = .post g c u d → code j = .post g c u d → i = j
  residual : I → Type
  split : ∀ i, A i ≃ Digest × residual i

/-- Low bits are the second coordinate of the standard mixed-radix product. -/
def lowPair : Digest ≃ Nonce × Fin (2^192) :=
  (finCongr (show 2^256 = 2^192 * 2^64 by decide +kernel)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))

def Layout.low (_s : Layout A) (d : Digest) : Nonce := (lowPair d).1

def Layout.word (s : Layout A) (w : Tape A) (i : I) := (s.split i (w i)).1

variable [DecidableEq I]

def Layout.prefix (s : Layout A) (i : I) : I :=
  match s.code i with
  | .work c u => s.start c u
  | _ => i

/-- Only the first unknown quantity of the receipt is charged. -/
def guessed (s : Layout A) (l : List I) (j : I) :=
  ∃ g c u d, s.code j = .post g c u d ∧
    (g ∉ earlier l j ∨ s.work c u ∉ earlier l j)

def route (s : Layout A) (l : List I) (j : I) : I :=
  match s.code j with
  | .post g c u _ =>
    if g ∉ earlier l j then g else s.work c u
  | _ => j

def guessWord (s : Layout A) (l : List I) (j : I) : Digest :=
  match s.code j with
  | .post g c _ d => if g ∉ earlier l j then c else d
  | _ => 0

def nonce (s : Layout A) (j : I) : Nonce :=
  match s.code j with
  | .post _ _ u _ => u
  | _ => 0

def target (s : Layout A) (w : Tape A) (i : I) : Digest :=
  match s.code i with
  | .work c _ => c
  | _ => s.word w i

def targets (s : Layout A) (w : Tape A) (l : List I) (i : I) : Finset Digest :=
  ((earlier l i).toFinset.filter fun j =>
    (s.code j).isGate ∨ (s.code j).isWork).image (target s w)

def collision (s : Layout A) (w : Tape A) (l : List I) (i : I) :=
  s.word w i ∈ targets s w l i

/-- A regular challenge identifies a unique gate before this work read.
The low threshold to use is fixed at the time of this read. -/
def gate (s : Layout A) (w : Tape A) (l : List I) (i : I) : Bool :=
  decide (∃ g ∈ earlier l i, s.code g = .gate true ∧ s.word w g = target s w i ∧
    ¬ collision s w l g)

def ticket (s : Layout A) (w : Tape A) (l : List I) (j : I) : I :=
  match s.code j with
  | .post g c u _ =>
    if g ∈ earlier l j ∧ s.work c u ∈ earlier l j ∧ collision s w l g then g
    else route s l j
  | _ => j

def legal (s : Layout A) (w : Tape A) (l : List I) (j : I) (g : I) :=
  ∃ c u d b, s.code j = .post g c u d ∧ s.code g = .gate b ∧
    g ∈ earlier l j ∧ s.work c u ∈ earlier l j ∧
    s.word w g = c ∧ s.word w (s.work c u) = d ∧ s.low d < cut b

def book (s : Layout A) (w : Tape A) (l : List I) : History I where
  raw := l.toFinset.filter fun i => (s.code i).isRaw
  work := l.toFinset.filter fun i => (s.code i).isWork
  perm := l.toFinset.filter fun i => (s.code i).isPerm
  keys := l.toFinset.filter fun i => (s.code i).isKey
  external := (l.toFinset.filter fun i => s.code i = .external).card
  clock := l.idxOf
  prior := fun _ => (l.toFinset.filter fun i => (s.code i).isKey).card +
    (l.toFinset.filter fun i => s.code i = .external).card
  workPrefix := s.prefix
  firstEdge := id
  gate := gate s w l
  regular := l.toFinset.filter fun j => ∃ g, legal s w l j g ∧ ¬ collision s w l g
  success := l.toFinset.filter fun i =>
    (s.code i).isWork ∧ s.low (s.word w i) < cut (gate s w l i)
  repeated := l.toFinset.filter fun j => ∃ g, legal s w l j g ∧ collision s w l g
  irregular := l.toFinset.filter fun i => (s.code i).isGate ∧ collision s w l i
  guessed := l.toFinset.filter (guessed s l)
  ticket := ticket s w l
  nonce := nonce s
  hit := fun j => decide (s.word w (route s l j) = guessWord s l j)

def log (s : Layout A) (p : Joint.Program A H R) (w : Tape A) :=
  book s w (calls p w)

def cost (s : Layout A) (p : Joint.Program A H R) (w : Tape A) : ℚ :=
  let h := log s p w
  h.M + h.D + h.P + h.U

def Ordered (s : Layout A) (p : Joint.Program A H R) : Prop :=
  ∀ w i c u, i ∈ calls p w → s.code i = .work c u → s.start c u ∈ earlier (calls p w) i

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def Layout.draw (s : Layout A) (i : I) : Joint.Source (A i) Digest :=
  Joint.Source.ofSplit (s.split i)

def Layout.pivot (s : Layout A) (i : I) : Joint.Source (A i) Nonce :=
  Joint.Source.ofSplit ((s.split i).trans ((Equiv.prodCongr lowPair (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _)))

end RationalSwitch.Journal
