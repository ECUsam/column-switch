import SnapshotPage
import CheckedRead

/-! The first snapshot can be rebuilt by a public client before the
current answer has arrived. Filling in the unobserved part of each label
is harmless because the parser reads only its visible digest. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Snapshot
open Journal Joint Compose Merkle Numeric Wire
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {I H R : Type} {A V : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} {p : Program A H R}
variable (m : Machine spec p) (v : Visible spec V)
variable {B F : Type} {c : Bool}

def cut (t : Bool) (d : Digest) (xs : List (Sigma V)) :=
  match first m t d (xs.map Sigma.fst) with
  | some u => Visible.before u xs
  | none => xs

theorem trim {l : List I} {u i : I} {t : Bool} {d : Digest} (vv : Tape V)
    (fu : first m t d l = some u) (hu : u = i ∨ u ∈ earlier l i) :
    cut m t d (tracePrefix vv (earlier l i)) = tracePrefix vv (earlier l u) := by
  have hm := (first_some m).mp fu
  have proj (js : List I) : (tracePrefix vv js).map Sigma.fst = js := by
    simp [tracePrefix, Function.comp_def]
  unfold cut
  rw [proj]
  rcases hu with rfl | hu
  · rw [(first_none m).mpr hm.2]
  · have f : first m t d (earlier l i) = some u := by
      apply (first_some m).mpr
      rw [Journal.nested hu]
      exact ⟨⟨hu,hm.1.2⟩,hm.2⟩
    rw [f]
    exact (Visible.before_trace vv _ _).trans (congrArg (tracePrefix vv) (Journal.nested hu))

variable [∀ i, Nonempty (A i)]

def fill (x : Sigma V) : Sigma A :=
  let extra := (v.split x.1 (Classical.choice (inferInstance : Nonempty (A x.1)))).2
  ⟨x.1, (v.split x.1).symm (x.2,extra)⟩

theorem public_push (s : Memory I) (x : Sigma A) :
    m.push s (fill v (v.project x)).1 (fill v (v.project x)).2 =
      m.push s x.1 x.2 := by
  obtain ⟨j,a⟩ := x
  let extra := (v.split j (Classical.choice (inferInstance : Nonempty (A j)))).2
  let b := (v.split j).symm ((v.split j a).1,extra)
  have hd : (spec.split j b).1 = (spec.split j a).1 := by
    rw [← v.correct, ← v.correct]
    simp [b]
  change m.push s j b = m.push s j a
  unfold Machine.push
  rw [hd]

theorem public_replay (xs : List (Sigma A)) :
    m.snapshot ((xs.map v.project).map (fill v)) = m.snapshot xs := by
  have h : m.history ((xs.map v.project).map (fill v)) = m.history xs := by
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x ih =>
      unfold Machine.history at ih ⊢
      simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih, public_push]
  have ids : Machine.addresses ((xs.map v.project).map (fill v)) = Machine.addresses xs := by
    simp only [Machine.addresses, List.map_map]
    rfl
  unfold Machine.snapshot
  rw [ids,h]

def visibleLookup (t : Bool) (d : Digest) (xs : List (Sigma V)) (pos : ℕ) :=
  let s := m.snapshot ((cut m t d xs).map (fill v))
  if h : ∃ data, Opened m.compact t d s.past s.record pos data
  then some (Classical.choose h)
  else none

theorem visibleLookup_eq {w : Tape A} {u i : I} {t : Bool} {d : Digest}
    (hu : u = i ∨ u ∈ earlier (calls p w) i) (reg : m.registered w u t d) :
    visibleLookup m v t d ((tracePrefix w (earlier (calls p w) i)).map v.project) =
      lookup m w t d := by
  obtain ⟨j,hj,prev⟩ := first_before m reg
  have e : j = i ∨ j ∈ earlier (calls p w) i := by
    rcases prev with rfl | prev
    · exact hu
    rcases hu with rfl | hu
    · exact Or.inr prev
    exact Or.inr ((first_iff _ _ _).mpr
      (lt_trans ((first_iff _ _ _).mp prev) ((first_iff _ _ _).mp hu)))
  have pre : cut m t d ((tracePrefix w (earlier (calls p w) i)).map v.project) =
      (tracePrefix w (earlier (calls p w) j)).map v.project := by
    rw [v.project_trace, v.project_trace]
    exact trim m _ hj e
  funext x
  unfold visibleLookup
  rw [pre,public_replay,lookup,hj]
  rfl

variable (codec : Codec B F c) (d : Digest)

def visibleHead [Zero F] (l : Bool) (xs : List (Sigma V)) : Page F l :=
  let read := fun j : Fin (headLen l) => (visibleLookup m v false d xs j.val).bind codec.head
  ⟨univ.filter (fun j => (read j).isSome),fun j => (read j).getD 0⟩

def visibleTail [Zero B] (xs : List (Sigma V)) : TailPage B c :=
  let read := fun j : Fin (points c) => (visibleLookup m v true d xs j.val).bind codec.tail
  ⟨codec.points,codec.distinct,fun k j => (read j).getD 0 k,
   univ.filter (fun j => (read j).isSome)⟩

theorem visibleHead_eq [Zero F] {w : Tape A} {i u : I}
    (hu : u = i ∨ u ∈ earlier (calls p w) i) (reg : m.registered w u false d) (l : Bool) :
    visibleHead m v codec d l ((tracePrefix w (earlier (calls p w) i)).map v.project) =
      headPage m w codec d l := by
  unfold visibleHead
  rw [visibleLookup_eq m v hu reg]
  rfl

theorem visibleTail_eq [Zero B] {w : Tape A} {i u : I}
    (hu : u = i ∨ u ∈ earlier (calls p w) i) (reg : m.registered w u true d) :
    visibleTail m v codec d ((tracePrefix w (earlier (calls p w) i)).map v.project) =
      tailPage m w codec d := by
  unfold visibleTail
  rw [visibleLookup_eq m v hu reg]
  rfl

end RationalSwitch.Snapshot
