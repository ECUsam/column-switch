import HeadAuth
import StreamPaper

/-! Only actual positions in a finite record of attempts can give
openings. The slot is a small type even when the mathematical decoded
path contains a type-valued witness. Failed decodes have no slot. -/
open scoped Classical
noncomputable section
namespace CST2.OpeningFile
open TensorProfile Tensor PathOpening GeneratedSetup ConcreteTrace PermPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

abbrev Row (F : Type) (a : ℕ) := Word Bool a → F
abbrev Request (S B R : Type) := S × digest × List Bool × B × R

variable {U A S B R F L C : Type} [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C] {a b p : ℕ} {u : Family}

abbrev matrix (F : Type) [Field F] [Fintype F] (u : Family) (x : World F u) :=
  (StreamPaper.direct F u).head x

structure Packet (S B R F L C : Type) [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (a b p : ℕ) (u : Family) (x : World F u) where
  input : HeadRead.Input F L C a b (matrix F u x) (profile u p).head.T
  archive : HeadAuth.Archive S B input
  tail : List (Request S B R)

structure Format (U A S B R F L C : Type) [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (a b p : ℕ) (u : Family) where
  items : U → List A
  unpack : A → (x : World F u) → Option (Packet S B R F L C a b p u x)
  decode : S → List Bool → B → Option (Row F a ⊕ R)

variable (d : Format U A S B R F L C a b p u)
structure Index where
  result : U
  ix : Fin (d.items result).length
  seed : World F u
  hit : (d.unpack ((d.items result).get ix) seed).isSome

variable (i : Index d)

def get : Packet S B R F L C a b p u i.seed :=
  (d.unpack ((d.items i.result).get i.ix) i.seed).get i.hit

theorem unpacked :
    d.unpack ((d.items i.result).get i.ix) i.seed = some (get d i) :=
  (Option.some_get i.hit).symm

def tr := HeadRead.read (get d i).input

def cols : Columns (tr d i) (matrix F u i.seed) (profile u p).head.T :=
  HeadRead.columns (get d i).input

theorem row (j : Fin (tr d i).visible) (v : Word Bool b) :
    (tr d i).D j v =
      matrix F u i.seed ((get d i).input.addr j) (HeadRead.index (get d i).input.width v) :=
  HeadRead.coordinate (get d i).input j v

def asks (s : S) (h : digest) (path : List Bool) (body : B) : Row F a ⊕ R → Prop
  | .inl y => HeadAuth.ask (get d i).archive s h path body y
  | .inr y => (s,h,path,body,y) ∈ (get d i).tail

def reader (run : Graph → Option (World F u)) :
    CheckedLog.Reader (Graph × U) (Index d) S B (Row F a ⊕ R) F L C a b where
  transcript _ j := tr d j
  complete z j := j.result = z.2 ∧ run z.1 = some j.seed
  decode := d.decode
  requests _ j := asks d j

variable (run : Graph → Option (World F u)) (z : Graph × U)
theorem complete_iff : (∃ j, (reader d run).complete z j) ↔
    ∃ x, run z.1 = some x ∧ ∃ n : Fin (d.items z.2).length,
      (d.unpack ((d.items z.2).get n) x).isSome := by
  constructor
  · rintro ⟨⟨v,n,x,h⟩,hv,hx⟩
    change v = z.2 at hv
    subst v
    exact ⟨x,hx,n,h⟩
  · rintro ⟨x,hx,n,h⟩
    exact ⟨⟨z.2,n,x,h⟩,rfl,hx⟩

theorem shared (j : Index d) (hi : (reader d run).complete z i)
    (hj : (reader d run).complete z j) : i.seed = j.seed :=
  Option.some.inj (hi.2.symm.trans hj.2)

end CST2.OpeningFile
#print axioms CST2.OpeningFile.unpacked
#print axioms CST2.OpeningFile.row
#print axioms CST2.OpeningFile.complete_iff
#print axioms CST2.OpeningFile.shared
