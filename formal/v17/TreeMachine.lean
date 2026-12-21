import StreamCausal
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! B.2. Query procedures with non-tree coins and an independent tree
tape. The final dummy digest is never inspected by either procedure.
It is exchanged with the next answer to give a uniform coordinate. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.TreeMachine
open TreeFreeze TreeCount WorkNumbers

abbrev Other (Y D : Type) (t : ℕ) := Y × (Fin t → D)
abbrev Tape (Y D : Type) (t : ℕ) := Other Y D t × D
abbrev Row (S D : Type) := S → Option D

variable {S B D Y : Type} {t : ℕ}

def swapAt (k : ℕ) : Tape Y D t ≃ Other Y D t × D :=
  if hk : k < t then
    let i : Fin t := ⟨k,hk⟩
    { toFun := fun w => ((w.1.1,update w.1.2 i w.2),w.1.2 i)
      invFun := fun w => ((w.1.1,update w.1.2 i w.2),w.1.2 i)
      left_inv := by intro w; simp
      right_inv := by intro w; simp }
  else Equiv.refl _

/-- At time k the procedure can inspect k answers and all other coins. -/
def past (w : Tape Y D t) (k : ℕ) : Y × (Fin k → D) :=
  (w.1.1,fun i => if h : i.val < t then w.1.2 ⟨i.val,h⟩ else w.2)

theorem past_eq {k : ℕ} (hk : k < t) (x : Other Y D t) (u v : D)
    {j : ℕ} (hj : j ≤ k) :
    past ((swapAt k).symm (x,u)) j = past ((swapAt k).symm (x,v)) j := by
  unfold swapAt
  rw [dite_eq_left hk]
  apply Prod.ext
  · rfl
  funext i
  have lt := lt_of_lt_of_le i.isLt hj
  have h := lt_trans lt hk
  have ne : (⟨i.val,h⟩ : Fin t) ≠ ⟨k,hk⟩ := fun e => lt.ne (congrArg Fin.val e)
  change (if hi : i.val < t then update x.2 ⟨k,hk⟩ u ⟨i.val,hi⟩ else x.2 ⟨k,hk⟩) =
    (if hi : i.val < t then update x.2 ⟨k,hk⟩ v ⟨i.val,hi⟩ else x.2 ⟨k,hk⟩)
  rw [dite_eq_left h,dite_eq_left h,update_of_ne ne,update_of_ne ne]

structure Machine (Y S B D : Type) (t : ℕ) where
  ask : ∀ k, Y × (Fin k → D) → Option (Address S × B)
  emit : ∀ k, Y × (Fin k → D) → List (Row S D)
  m : Tape Y D t → ℕ
  cap : ∀ w, m w ≤ t
  active : ∀ w k, k < t → (k < m w ↔ (ask k (past w k)).isSome)

variable (A : Machine Y S B D t)

def rows (w : Tape Y D t) : List (ℕ × Row S D) :=
  (List.range (A.m w + 1)).flatMap fun k =>
    (A.emit k (past w k)).map (Prod.mk k)

def issue (w : Tape Y D t) (r : ℕ) : Registers S D r :=
  fun i s => (rows A w)[i.val]?.bind (fun b => (b.2 s).map (Prod.mk b.1))

theorem observed (w : Tape Y D t) {r k : ℕ}
    (n : (rows A w).length ≤ r) (hk : k ≤ A.m w) (s : S) (h : D) :
    (∃ i, ∃ j ≤ k, issue A w r i s = some (j,h)) ↔
    ∃ j ≤ k, ∃ row ∈ A.emit j (past w j), row s = some h := by
  constructor
  · rintro ⟨i,j,hj,e⟩
    unfold issue at e
    cases hi : (rows A w)[i.val]? with
    | none => simp [hi] at e
    | some b =>
      rw [hi] at e
      have mem := List.mem_of_getElem? hi
      obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp mem
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hl
      cases hv : row s with
      | none => simp [hv] at e
      | some d =>
        simp only [Option.bind_some,hv,Option.map_some,
          Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨_,hj,row,hr,hv⟩
  · rintro ⟨j,hj,row,hr,hv⟩
    have mem : (j,row) ∈ rows A w := List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨row,hr,rfl⟩⟩
    obtain ⟨i,lt,eq⟩ := List.getElem_of_mem mem
    refine ⟨⟨i,lt_of_lt_of_le lt n⟩,j,hj,?_⟩
    simp [issue,List.getElem?_eq_getElem lt,eq,hv]

def lines (w : Tape Y D t) (i : Fin (A.m w)) : Entry S B D :=
  let ht := lt_of_lt_of_le i.isLt (A.cap w)
  let q := (A.ask i.val (past w i.val)).get ((A.active w i.val ht).mp i.isLt)
  ⟨q.1,q.2,w.1.2 ⟨i.val,ht⟩⟩

theorem answer (w : Tape Y D t) (i : Fin (A.m w)) :
    (lines A w i).out = (swapAt i.val w).2 := by
  unfold swapAt
  rw [dite_eq_left (lt_of_lt_of_le i.isLt (A.cap w))]
  rfl

theorem input_eq (w w' : Tape Y D t) {k : ℕ} (hk : k < A.m w) (hk' : k < A.m w')
    (same : past w k = past w' k) :
    (lines A w ⟨k,hk⟩).addr = (lines A w' ⟨k,hk'⟩).addr ∧
    (lines A w ⟨k,hk⟩).body = (lines A w' ⟨k,hk'⟩).body := by
  have aux {a b : Option (Address S × B)} (e : a = b) (ha : a.isSome) (hb : b.isSome) :
      a.get ha = b.get hb := by subst b; rfl
  have eq := aux (congrArg (A.ask k) same)
    ((A.active w k (lt_of_lt_of_le hk (A.cap w))).mp hk)
    ((A.active w' k (lt_of_lt_of_le hk' (A.cap w'))).mp hk')
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem view_eq {r r' : ℕ}
    (k : ℕ) (hk : k < t) (w w' : Tape Y D t)
    (n : (rows A w).length ≤ r) (n' : (rows A w').length ≤ r')
    (same : ∀ j ≤ k, past w j = past w' j) :
    TreeHistory.view (lines A w) (issue A w r) k =
      TreeHistory.view (lines A w') (issue A w' r') k := by
  have active : k < A.m w ↔ k < A.m w' := by
    rw [A.active w k hk,A.active w' k hk,same k le_rfl]
  by_cases h : k < A.m w
  · have h' := active.mp h
    simp only [TreeHistory.view,dite_eq_left h,dite_eq_left h',Option.some.injEq,
      Prod.mk.injEq]
    refine ⟨?_,(input_eq A w w' h h' (same k le_rfl)).1,?_⟩
    · funext i
      have lt := lt_trans i.isLt hk
      have eq := congrFun (congrArg Prod.snd (same k le_rfl)) i
      simp only [past,dite_eq_left lt] at eq
      obtain ⟨ea,eb⟩ := input_eq A w w' (lt_trans i.isLt h) (lt_trans i.isLt h')
        (same i.val i.isLt.le)
      exact Entry.mk.injEq _ _ _ _ _ _ |>.mpr ⟨ea,eb,eq⟩
    · funext s d
      apply propext
      rw [observed A w n h.le,observed A w' n' h'.le]
      refine exists_congr fun j => and_congr_right fun hj => ?_
      rw [same j hj]
  · have h' := mt active.mpr h
    simp only [TreeHistory.view,dite_eq_right h,dite_eq_right h']


variable {Ω : Type} [Fintype Ω] [Fintype D] {p : Profile}

/-- A single reindexing of the experiment suffices for every digest draw. -/
def data (iso : Ω ≃ Tape Y D t) (L : StreamUnion.Log Ω t p) (slot : B → Bool → D)
    (P U : Ω → ℕ)
    (size : Fintype.card D = 2^256)
    (n : ∀ w, (rows A (iso w)).length ≤ (L.path w).keys.card + U w)
    (hn : ∀ w, (L.path w).keys.card ≤ P w)
    (hc : ∀ w, A.m (iso w) + P w + U w + (L.path w).work.card ≤ t) :
    StreamCausal.Data S B D (Other Y D t) L where
  slot := slot
  m := fun w => A.m (iso w)
  lines := fun w => lines A (iso w)
  e := fun k => iso.trans (swapAt k)
  U := U
  P := P
  R := fun w => issue A (iso w) _
  size := size
  out := fun w => answer A (iso w)
  causal := by
    intro k hk x u v
    let a := (iso.trans (swapAt k)).symm (x,u)
    let b := (iso.trans (swapAt k)).symm (x,v)
    apply view_eq A k hk (iso a) (iso b) (n a) (n b)
    intro j hj
    simpa only [a,b,Equiv.symm_trans_apply,Equiv.apply_symm_apply] using past_eq hk x u v hj
  hn := hn
  hc := hc

end CST2.TreeMachine
#print axioms CST2.TreeMachine.past_eq
#print axioms CST2.TreeMachine.observed
#print axioms CST2.TreeMachine.answer
#print axioms CST2.TreeMachine.input_eq
#print axioms CST2.TreeMachine.view_eq
