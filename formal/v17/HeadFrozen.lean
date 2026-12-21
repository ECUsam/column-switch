import HeadAuth
import HeadFrozenPath
import Mathlib.Data.Finset.Sort

/-! Full-log variant. Inspect every physical location at the registered
prefix and retain it exactly when its body decodes. The ordinal index,
physical address, body and symbol are determined before any choice of
challenge or tail. The enumerated leaves need not have been requested. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HeadFrozen
open Tensor ConcreteTrace TreeFreeze HeadAuth
open Lift Coordinates RecordGeometry CST2.Bind Head
set_option maxHeartbeats 3000000
set_option maxRecDepth 9400

structure Source (S B F : Type) (a M : ℕ) where
  tree : S
  root : digest
  log : Fin M → Entry S B digest
  slot : B → Bool → digest
  birth : S → digest → ℕ
  decode : S → List Bool → B → Option (Word Bool a → F)

variable {S B F : Type} [DecidableEq S] {a M : ℕ} (s : Source S B F a M)

def payload (j : Fin 65536) : Option B :=
  readPath s.log s.slot (s.birth s.tree s.root) (s.tree,[]) s.root (route j)

def tab (j : Fin 65536) : Option (Word Bool a → F) :=
  (payload s j).bind (s.decode s.tree (route j))

def positions := univ.filter fun j => (tab s j).isSome
/-- Keep definitional equality from enumerating every physical address
while checking a dependent record. The numerical value is certified below. -/
opaque count {X : Type} (f : Finset X) : {n : ℕ // f.card = n} := ⟨f.card,rfl⟩

def visible := (count (positions s)).val

theorem size : (positions s).card = visible s := (count (positions s)).property
def addr : Fin (visible s) ↪ Fin 65536 := ((positions s).orderEmbOfFin (size s)).toEmbedding

theorem increasing : StrictMono (addr s) := ((positions s).orderEmbOfFin (size s)).strictMono

theorem present (i : Fin (visible s)) : (tab s (addr s i)).isSome :=
  (mem_filter.mp ((positions s).orderEmbOfFin_mem (size s) i)).2

theorem has_body (i : Fin (visible s)) : (payload s (addr s i)).isSome := by
  have h := present s i
  unfold tab at h
  cases e : payload s (addr s i) with
  | none => rw [e] at h; contradiction
  | some _ => rfl

def Y (i : Fin (visible s)) := (tab s (addr s i)).get (present s i)
def body (i : Fin (visible s)) := (payload s (addr s i)).get (has_body s i)

theorem value_at (i : Fin (visible s)) : tab s (addr s i) = some (Y s i) :=
  (Option.some_get (present s i)).symm

theorem body_at (i : Fin (visible s)) : payload s (addr s i) = some (body s i) :=
  (Option.some_get (has_body s i)).symm

theorem decoded (i : Fin (visible s)) :
    s.decode s.tree (route (addr s i)) (body s i) = some (Y s i) := by
  have h := value_at s i
  rw [tab,body_at] at h
  exact h

theorem covered (j : Fin 65536) (y : Word Bool a → F) (h : tab s j = some y) :
    ∃ i, addr s i = j := by
  change j ∈ Set.range ((positions s).orderEmbOfFin (size s))
  rw [range_orderEmbOfFin]
  exact mem_filter.mpr ⟨mem_univ _,by rw [h]; rfl⟩

theorem exact_table (j : Fin 65536) (y : Word Bool a → F) :
    tab s j = some y ↔ ∃ i, addr s i = j ∧ Y s i = y := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := covered s _ _ h
    exact ⟨i,rfl,Option.some.inj ((value_at s i).symm.trans h)⟩
  · rintro ⟨i,rfl,rfl⟩
    exact value_at s i

theorem before_registration (i : Fin (visible s)) :
    Path s.log s.slot (s.birth s.tree s.root) (s.tree,[]) s.root
      (route (addr s i)) (body s i) :=
  HeadFrozenPath.replay s.log s.slot (fun _ h => h) _ _ _ _ (body_at s i)

theorem logged (i : Fin (visible s)) :
    Path s.log s.slot M (s.tree,[]) s.root (route (addr s i)) (body s i) :=
  HeadFrozenPath.replay s.log s.slot (fun j _ => j.isLt) _ _ _ _ (body_at s i)

/-- In the absence of the tree event, every independently authenticated
decoded row is included, with its original body and decoded value. -/
theorem included (ok : ¬Bad s.log s.slot s.birth)
    (j : Fin 65536) (u : B) (y : Word Bool a → F)
    (hp : Path s.log s.slot M (s.tree,[]) s.root (route j) u)
    (hd : s.decode s.tree (route j) u = some y) :
    ∃ i, addr s i = j ∧ body s i = u ∧ Y s i = y := by
  have hu : payload s j = some u := trace s.log s.slot s.birth ok _ _ _ _ u hp
    (before s.log s.slot s.birth ok)
  have hy : tab s j = some y := by rw [tab,hu]; exact hd
  obtain ⟨i,rfl,hv⟩ := (exact_table s j y).mp hy
  exact ⟨i,rfl,Option.some.inj ((body_at s i).symm.trans hu),hv⟩

variable [Field F]

/-- No row, symbol, address map or cardinality is an input here. -/
structure Input (s : Source S B F a M) (L C : Type) [Field L] [Algebra F L]
    [Fintype L] [Fintype C] (b : ℕ)
    (G : Fin 65536 → Fin 16384 → F) (T : ℕ) where
  width : 2^b ≤ 16384
  z : Word L a × Word L b
  v : L
  q₀ : Claim F L a b
  q : C → Claim F L a b
  w : Draw L C a
  star : C
  val : Word Bool a → L
  view : FinishHead.View F L C a b
  answer : L
  count : ℕ
  tail : ProtocolPath.Path L (FinishHead.state (HeadRead.selected G width (addr s))
    (Y s) q₀ q w (addr s)) T count

variable {s} {L C : Type} [Field L] [Algebra F L] [Fintype L] [Fintype C]
  {b T : ℕ} {G : Fin 65536 → Fin 16384 → F} (r : Input s L C b G T)

def actual : HeadRead.Input F L C a b G T :=
  ⟨r.width,visible s,addr s,Y s,r.z,r.v,r.q₀,r.q,r.w,r.star,r.val,r.view,
    r.answer,r.count,r.tail⟩

def pack : Archive S B (actual r) := ⟨s.tree,s.root,body s⟩

theorem authenticated : HeadAuth.authenticated (pack r) s.log s.slot s.decode :=
  (auth_iff _ _ _ _).mpr fun i => ⟨logged s i,decoded s i⟩

theorem pinned :
    RootBinding.pinned (fun j => HeadRead.project F r.width (G j))
      (tab s) T r.z r.v (HeadRead.read (actual r)) :=
  ⟨rfl,rfl,rfl,addr s,fun _ => rfl,exact_table s⟩

end CST2.HeadFrozen
#print axioms CST2.HeadFrozen.size
#print axioms CST2.HeadFrozen.increasing
#print axioms CST2.HeadFrozen.present
#print axioms CST2.HeadFrozen.has_body
#print axioms CST2.HeadFrozen.value_at
#print axioms CST2.HeadFrozen.body_at
#print axioms CST2.HeadFrozen.decoded
#print axioms CST2.HeadFrozen.covered
#print axioms CST2.HeadFrozen.exact_table
#print axioms CST2.HeadFrozen.before_registration
#print axioms CST2.HeadFrozen.logged
#print axioms CST2.HeadFrozen.included
#print axioms CST2.HeadFrozen.authenticated
#print axioms CST2.HeadFrozen.pinned
