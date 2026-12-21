import PermTape

/-! Exact conditioning on a partial record of a product tape.
The record need not list the revealed values individually. Any event
determined by them has the same unused-coordinate factorization. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.StreamCell
open PermTape OnlineCells
set_option maxHeartbeats 1800000

abbrev Tape (I A U : Type) := (I → A) × U

variable {I A U : Type} {s : Finset (Tape I A U)} {i : I}

def setAt (w : Tape I A U) (i : I) (a : A) : Tape I A U :=
  (update w.1 i a, w.2)

def readAt (i : I) (w : Tape I A U) := w.1 i

theorem get_set (w : Tape I A U) (i : I) (a : A) :
    readAt i (setAt w i a) = a := by simp [readAt,setAt]

theorem put_put (w : Tape I A U) (i : I) (a b : A) :
    setAt (setAt w i a) i b = setAt w i b := by
  simp [setAt,update_idem]

theorem put_get (w : Tape I A U) (i : I) :
    setAt w i (readAt i w) = w := by simp [setAt,readAt]

def Based (seen : I → Prop) (s : Finset (Tape I A U)) : Prop :=
  ∀ w ∈ s, ∀ v : Tape I A U, w.2 = v.2 → (∀ j, seen j → w.1 j = v.1 j) → v ∈ s

def Free (s : Finset (Tape I A U)) (i : I) : Prop :=
  ∀ w ∈ s, ∀ a, setAt w i a ∈ s

theorem unused {seen : I → Prop} (h : Based seen s) (hi : ¬seen i) : Free s i := by
  intro w hw a
  refine h w hw _ rfl (fun j hj => ?_)
  have ne : j ≠ i := by rintro rfl; exact hi hj
  simp [setAt,ne]

theorem extend {before now : I → Prop} {B : Type} (h : Based before s)
    (sub : ∀ j, before j → now j) (hi : now i) (f : A → B) (b : B) :
    Based now (child s (fun w => f (readAt i w)) b) := by
  intro w hw v hu ha
  obtain ⟨hw,hb⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨h w hw v hu (fun j hj => ha j (sub j hj)),?_⟩
  exact (congrArg f (ha i hi)).symm.trans hb

/-- Replacing the selected coordinate by a fixed basepoint retains all
other coordinates and gives a canonical residual cell. -/
def peel (h : Free s i) (a : A) :
    s ≃ A × ↥(child s (readAt i) a) where
  toFun w := (readAt i w.val, ⟨setAt w.val i a,
    mem_filter.mpr ⟨h _ w.property _,get_set ..⟩⟩)
  invFun x := ⟨setAt x.2.val i x.1,h _ (mem_filter.mp x.2.property).1 _⟩
  left_inv w := Subtype.ext ((put_put ..).trans (put_get ..))
  right_inv x := by
    refine Prod.ext (get_set ..) (Subtype.ext ?_)
    change setAt (setAt x.2.val i x.1) i a = x.2.val
    rw [put_put]
    exact (congrArg (setAt x.2.val i) (mem_filter.mp x.2.property).2.symm).trans (put_get ..)

def whole (A : Type) [Fintype A] : A ≃ ↥(univ : Finset A) where
  toFun a := ⟨a,mem_univ a⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

def takeCoord [Fintype A] (h : Free s i) (a : A) :
    Roll s (univ : Finset A) where
  Tail := ↥(child s (readAt i) a)
  fin := inferInstance
  e := (peel h a).trans (Equiv.prodCongr (whole A) (Equiv.refl _))
  u := readAt i
  read _ := rfl

theorem independent [Fintype A] (h : Free s i) (a : A) :
    ((child s (readAt i) a).card : ℚ) = s.card * (1 / (Fintype.card A : ℚ)) := by
  simpa only [takeCoord,mem_univ,ite_true,card_univ] using uniform (takeCoord h a) a

end CST2.StreamCell
#print axioms CST2.StreamCell.get_set
#print axioms CST2.StreamCell.put_put
#print axioms CST2.StreamCell.put_get
#print axioms CST2.StreamCell.unused
#print axioms CST2.StreamCell.extend
#print axioms CST2.StreamCell.independent
