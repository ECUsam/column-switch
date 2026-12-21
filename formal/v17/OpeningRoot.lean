import OpeningEvent
import HeadFrozenRoot

/-! Link the actual packet event to uniqueness for a full frozen root.
The two records may select different subsets of visible positions. -/
open scoped Classical
noncomputable section
namespace CST2.OpeningRoot
open OpeningFile TensorProfile PathOpening GeneratedSetup ConcreteTrace PermPath CheckedLog
set_option maxRecDepth 11500
set_option maxHeartbeats 2700000

variable {U A S B R F L C : Type} [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C] {a b p : ℕ} {u : Family}
    (d : OpeningFile.Format U A S B R F L C a b p u) (run : Graph → Option (World F u))
    (child : B → Bool → digest) (z : End S B (Graph × U))
    (birth : S → digest → ℕ) {x : World F u}
    (r : Packet S B R F L C a b p u x)

def decode (s : S) (v : List Bool) (bdy : B) : Option (Row F a) :=
  match d.decode s v bdy with
  | some (.inl y) => some y
  | _ => none

def source : HeadFrozen.Source S B F a z.count :=
  ⟨r.archive.tree,r.archive.root,z.entries,child,birth,decode d⟩

def Accepted : Prop :=
  (∃ j : Fin (d.items z.context.2).length,
    d.unpack ((d.items z.context.2).get j) x = some r) ∧
  OpeningEvent.full d child z r ∧ (opening (HeadRead.read r.input)).accept

theorem successful (no : ¬OpeningEvent.event d run child z)
    (hx : run z.context.1 = some x) (ok : Accepted d child z r) :
    success (HeadRead.read r.input) := by
  obtain ⟨⟨j,hj⟩,au,ha⟩ := ok
  exact of_not_not fun bad => no ⟨x,hx,j,r,hj,au,ha,bad⟩

theorem authenticated (ok : Accepted d child z r) :
    HeadAuth.authenticated r.archive z.entries child (decode d) := by
  apply (HeadAuth.auth_iff _ _ _ _).mpr
  intro i
  obtain ⟨hp,hd⟩ := ok.2.1.1 i
  refine ⟨hp,?_⟩
  rw [decode,hd]

variable [DecidableEq S]

theorem common (r' : Packet S B R F L C a b p u x)
    (no : ¬OpeningEvent.event d run child z) (hx : run z.context.1 = some x)
    (ok : Accepted d child z r) (ok' : Accepted d child z r')
    (tree : r'.archive.tree = r.archive.tree) (root : r'.archive.root = r.archive.root)
    (safe : ¬TreeFreeze.Bad z.entries child birth)
    (hz : HeadFrozenRoot.good (source d child z birth r) r.input)
    (sameZ : r'.input.z = r.input.z) (sameV : r'.input.v = r.input.v) :
    (opening (HeadRead.read r.input)).out = (opening (HeadRead.read r'.input)).out :=
  (HeadFrozenRoot.common (source d child z birth r) r.archive r'.archive safe
    ⟨rfl,rfl,authenticated d child z r ok⟩ ⟨tree,root,authenticated d child z r' ok'⟩
    hz sameZ sameV (successful d run child z r no hx ok)
    (successful d run child z r' no hx ok')).1

end CST2.OpeningRoot
#print axioms CST2.OpeningRoot.successful
#print axioms CST2.OpeningRoot.authenticated
#print axioms CST2.OpeningRoot.common
