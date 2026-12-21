import IssueEnd
import IssueClaim

/-! The terminal list is in wire order. Its first two entries are the
draw and batch. Every later entry tests that packet's actual challenge
against the vectors folded using all preceding challenges. -/
open scoped Classical
noncomputable section
namespace CST2.IssueEndList
open FlowNeedBase ReverseEnd ReverseBatch HonestEnd HonestRun Tensor ProtocolPath IssueClaim
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

variable {J E : Type} [Field E] [Fintype E] {Y : Type} {n T : ℕ} {a : State E Y n}

def Shape : Path E a T 0 → Prop
  | @Path.last _ _ _ _ _ k _ _b _d _x _w _η _ν t fs _wire => ordinary k t fs

def suffix : (k : ℕ) → Vec E k → Vec E k → List (Packet E) → List Test
  | k+1, x, y, p::ps =>
    .mk (accident x y p.g) p.challenge ::
      suffix k (fold p.challenge x) (fold p.challenge y) ps
  | _, _, _, _ => []

def tests : Path E a T 0 → List Test
  | .last b d x w η _ _ fs _ =>
    .mk (miss b T x) d :: .mk (cancel b x d) η :: suffix _ x w fs

theorem accepted {path : Path E a T 0} (ok : (program path).accept) : Shape path := by
  cases path with
  | last =>
    rw [program] at ok
    exact ok.2.1

variable {Q : Supply J} {k : ℕ} {x y : Vec E k} {t : Word E k} {fs : List (Packet E)}

theorem head {Z : Type} [Fintype Z] {f : Z → Prop} {z : Z} {xs : List Test}
    (h : Covered Q (.mk f z :: xs)) : (∃ j, Q j f z) ∧ Covered Q xs := by
  obtain ⟨key,all⟩ := h
  exact ⟨⟨key 0,all 0⟩,
    ⟨fun i => key i.succ,fun _ _ e => Fin.succ_injective _ (key.injective e)⟩,
    fun i => all i.succ⟩

theorem length (x y : Vec E k) (shape : ordinary k t fs) :
    fs.length = k ∧ (suffix k x y fs).length = k := by
  induction k generalizing fs with
  | zero =>
    cases fs with
    | nil => exact ⟨rfl,rfl⟩
    | cons => exact False.elim shape
  | succ k ih =>
    cases fs with
    | nil => exact False.elim shape
    | cons p ps =>
      rw [ordinary] at shape
      obtain ⟨l,r⟩ := ih (fold p.challenge x) (fold p.challenge y) shape.2.2.2
      rw [suffix,List.length_cons,List.length_cons,l,r]
      exact ⟨rfl,rfl⟩

theorem count {s : ℕ} {b : State E (Vec E k) n} {d : Fin s → Fin n} {η : Fin s → E}
    {ν : E} {wire : total b x d η = HonestBatch.dot y x - ν}
    (shape : Shape (.last (T:=T) b d x y η ν t fs wire)) :
    fs.length = k ∧ (tests (.last (T:=T) b d x y η ν t fs wire)).length = k+2 := by
  rw [Shape] at shape
  obtain ⟨l,r⟩ := length x y shape
  rw [tests,List.length_cons,List.length_cons,r]
  exact ⟨l,rfl⟩

theorem rounds (shape : ordinary k t fs) (h : Covered Q (suffix k x y fs)) :
    IssueEnd.rounds Q k x y fs := by
  induction k generalizing fs with
  | zero =>
    cases fs with
    | nil => trivial
    | cons => exact False.elim shape
  | succ k ih =>
    cases fs with
    | nil => exact False.elim shape
    | cons p ps =>
      rw [ordinary] at shape
      rw [suffix] at h
      obtain ⟨receipt,rest⟩ := head h
      rw [IssueEnd.rounds]
      exact ⟨receipt,ih shape.2.2.2 rest⟩

theorem slots {path : Path E a T 0} (shape : Shape path) {Q : Supply J}
    (h : Covered Q (tests path)) : IssueEnd.Slots Q path := by
  cases path with
  | last =>
    rw [Shape] at shape
    rw [tests] at h
    obtain ⟨draw,more⟩ := head h
    obtain ⟨batch,tail⟩ := head more
    rw [IssueEnd.Slots]
    exact ⟨draw,batch,shape,rounds shape tail⟩

end CST2.IssueEndList
#print axioms CST2.IssueEndList.accepted
#print axioms CST2.IssueEndList.head
#print axioms CST2.IssueEndList.length
#print axioms CST2.IssueEndList.count
#print axioms CST2.IssueEndList.rounds
#print axioms CST2.IssueEndList.slots
