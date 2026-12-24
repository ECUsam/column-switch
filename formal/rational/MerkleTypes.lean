import MerkleBase

/-! Tagged compression blocks and address-specific hazards. A wrapper's
*first* block is simultaneously a link and the parent of the top node.
The wrapper final has no slot. A work final is handled by the work tape. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle

structure Addr where
  tail : Bool
  h : ℕ
  idx : ℕ
deriving DecidableEq

def Addr.parent (a : Addr) : Addr := ⟨a.tail, a.h+1, a.idx/2⟩

theorem Addr.not_parent (a : Addr) : a ≠ a.parent := by
  intro e
  exact (Nat.ne_of_lt (Nat.lt_succ_self a.h)) (congrArg Addr.h e)

def wrapAt (c b : Bool) : Addr := ⟨b,depth c b + 1,0⟩

abbrev Block := Digest × Digest

/-- A link carries its entire partial payload. Leaf blocks are stored in
reverse arrival order, so extension takes one cons. -/
inductive Pending
  | leaf (a : Addr) (payload : List Block)
  | wrapper (tail : Bool) (top : Digest)
  | work (challenge : Digest) (nonce : Fin (2^64))

inductive Op
  | level (l : Level)
  | unused
  | link (p : Pending)
  | node (a : Addr) (block : Block)
  | leaf (a : Addr) (payload : List Block)
  | wrapper (tail : Bool) (top : Digest)
  | stub (a : Addr)
  | work

def Op.final (c : Bool) (o : Op) : Option Addr :=
  match o with
  | .node a _ | .leaf a _ | .stub a => some a
  | .wrapper b _ => some (wrapAt c b)
  | _ => none

def Op.slot (c : Bool) (o : Op) : Option (Addr × Block) :=
  match o with
  | .node a v => some (a,v)
  | .link (.wrapper b t) => some (wrapAt c b,t,t)
  | _ => none

def Op.isLink : Op → Prop
  | .link _ => True
  | _ => False

def Op.unusedInput : Op → Prop
  | .unused => True
  | _ => False

def Op.isWrapper : Op → Prop
  | .wrapper _ _ => True
  | _ => False

theorem exclusive {c : Bool} {o : Op} {a : Addr} {s : Block}
    (hf : o.final c = some a) (hs : o.slot c = some (a.parent,s)) : False := by
  cases o <;> simp [Op.final, Op.slot] at hf hs
  obtain ⟨e,_⟩ := hs
  exact a.not_parent (hf.symm.trans e)

def pick (a : Addr) (v : Block) : Digest := if a.idx % 2 = 0 then v.1 else v.2

structure Entry where
  input : Digest
  op : Op
  output : Digest

/-- Independent semantic tests on an old and a new input. -/
def Entry.linkAlias (e : Entry) (d : Digest) : Prop :=
  (e.op.isLink ∧ e.output = d) ∨ (e.op.unusedInput ∧ e.input = d)

def Entry.lateOrDuplicate (e : Entry) (c : Bool) (a : Addr) (d : Digest) : Prop :=
  (e.op.final c = some a ∧ e.output = d) ∨
    ∃ v, e.op.slot c = some (a.parent, v) ∧ pick a v = d

def Entry.aliasTarget (e : Entry) : Digest :=
  if e.op.isLink then e.output else e.input

def Entry.oldTarget (e : Entry) (c : Bool) (a : Addr) : Digest :=
  if e.op.final c = some a then e.output else
    match e.op.slot c with
    | some (_,v) => pick a v
    | none => e.input

theorem Entry.link_cover {e : Entry} {d : Digest} (h : e.linkAlias d) :
    e.aliasTarget = d := by
  rcases h with ⟨hl,hv⟩ | ⟨hu,hv⟩
  · simp [aliasTarget,hl,hv]
  · have hn : ¬ e.op.isLink := by
      cases h : e.op <;> simp [h, Op.isLink, Op.unusedInput] at hu ⊢
    simp [aliasTarget,hn,hv]

theorem Entry.old_cover {e : Entry} {c : Bool} {a : Addr} {d : Digest}
    (h : e.lateOrDuplicate c a d) : e.oldTarget c a = d := by
  rcases h with ⟨hf,hv⟩ | ⟨s,hs,hv⟩
  · simp [oldTarget,hf,hv]
  · have hn : e.op.final c ≠ some a := fun hf => exclusive hf hs
    simp [oldTarget,hn,hs,hv]

variable {I : Type}

/-- The snapshot at a completed prefix. Registration is indexed by
external delivery or first read of a key, independently of raw inputs. -/
structure Snapshot (I : Type) where
  iv : Digest
  c : Bool
  base : Level → Digest
  issued : Level → Prop
  past : Finset I
  record : I → Entry
  registered : Bool → Finset Digest

namespace Snapshot
variable (s : Snapshot I)

def starting (d : Digest) : Prop :=
  d = s.iv ∨ ∃ e : Level, e.valid s.c ∧ s.issued e ∧ ∃ j < 2^e.bits, mask (s.base e) j = d

def levelOverlap (l : Level) (d : Digest) : Prop :=
  l.valid s.c ∧ ((∃ j < 2^l.bits, mask d j = s.iv) ∨
    ∃ e : Level, e.valid s.c ∧ s.issued e ∧ e ≠ l ∧ l.bits ≤ e.bits ∧
      ∃ i < 2^l.bits, ∃ j < 2^e.bits, mask d i = mask (s.base e) j)

def hazard (o : Op) (d : Digest) : Prop :=
  (∃ l, o = .level l ∧ s.levelOverlap l d) ∨
  (o.isLink ∧ (s.starting d ∨ ∃ i ∈ s.past, (s.record i).linkAlias d)) ∨
  (∃ a, o.final s.c = some a ∧ ((∃ i ∈ s.past, (s.record i).lateOrDuplicate s.c a d) ∨
      (o.isWrapper ∧ d ∈ s.registered a.tail)))

def targets (o : Op) (j : I) : Digest :=
  if o.isLink then (s.record j).aliasTarget else
    match o.final s.c with
    | some a => (s.record j).oldTarget s.c a
    | none => s.iv

def regs (o : Op) : Finset Digest :=
  match o.final s.c with
  | some a => if o.isWrapper then s.registered a.tail else ∅
  | none => ∅

def rootSpace (o : Op) (k : Level) : Digest :=
  if o = .level k then s.iv else s.base k

def frame {X : Type} [Fintype X] (o : Op) (draw : Joint.Source X Digest) :
    Joint.Frame I X Digest :=
  ⟨draw,s.past,s.targets o,s.regs o,unionStarts s.c s.iv (s.rootSpace o)⟩

theorem covering {X : Type} [Fintype X] {o : Op} {d : Digest}
    (draw : Joint.Source X Digest) (h : s.hazard o d) : (s.frame o draw).Hit d := by
  unfold Joint.Frame.Hit frame
  dsimp only
  rcases h with ⟨l,rfl,hl⟩ | ⟨hl,hs|⟨j,hj,ha⟩⟩ | ⟨a,hf,hrest⟩
  · right; right
    have he : s.rootSpace (.level l) = (fun k => if k = l then s.iv else s.base k) := by
      funext k
      simp [rootSpace, eq_comm]
    rw [he]
    apply conflict_mem
    refine ⟨hl.1, hl.2.imp_right ?_⟩
    rintro ⟨e,v,_,ne,le,h'⟩
    exact ⟨e,v,ne,le,h'⟩
  · right; right
    rcases hs with rfl | ⟨e,v,_,j,hj,hj'⟩
    · exact mem_insert_self _ _
    have hn : o ≠ .level e := by intro eq; rw [eq] at hl; exact hl
    apply in_union v
    rw [rootSpace,ite_eq_right hn]
    exact coset_mem hj hj'
  · left
    exact ⟨j,hj,by rw [targets,ite_eq_left hl,Entry.link_cover ha]⟩
  · rcases hrest with ⟨j,hj,ha⟩ | ⟨hw,hd⟩
    · have hn : ¬ o.isLink := by cases o <;> simp [Op.isLink, Op.final] at hf ⊢
      left
      refine ⟨j,hj,?_⟩
      simp [targets,hn,hf,Entry.old_cover ha]
    · right; left
      simp [regs,hf,hw,hd]

end Snapshot
end RationalSwitch.Merkle
