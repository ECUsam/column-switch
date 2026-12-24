import MerkleHistory

/-! Real wrapper openings refer to the top digest in the first compression
block, never in the wrapper final. The parser finds that actual earlier
input by following the link. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle
open Journal Joint Compose

variable {I H R : Type} {A : I → Type} [DecidableEq I]
variable {spec : Layout A} {p : Program A H R}

theorem iv_no_wrapper {lite compact : Bool} {b : Bytes} {t : Bool} {d : Digest} :
    atIV lite compact b ≠ .wrapper t d := by
  unfold atIV
  dsimp only
  split_ifs <;> intro h <;> cases h

namespace Machine
variable (m : Machine spec p)

omit [DecidableEq I] in
theorem wrap_origin {s : Memory I} {x : Input} {t : Bool} {top : Digest}
    (h : m.classify s x = .wrapper t top) :
    s.links x.state = some (.wrapper t top) := by
  unfold classify at h
  split at h
  · exact False.elim (iv_no_wrapper h)
  split at h
  · dsimp only at h
    split at h <;> cases h
  cases e : s.links x.state with
  | none => simp [e] at h
  | some cursor =>
    rw [e] at h
    cases cursor with
    | leaf a data =>
      simp only [resume] at h
      split_ifs at h
    | work c u =>
      simp only [resume] at h
      split at h <;> cases h
    | wrapper b d =>
      simp only [resume] at h
      split at h
      · cases h; rfl
      · cases h

theorem push_link (s : Memory I) (i : I) (a : A i) {d : Digest} {x : Pending}
    (h : (m.push s i a).links d = some x) :
    s.links d = some x ∨
      (i ∉ s.seen ∧ (spec.code i).isRaw ∧ m.classify s (m.query i) = .link x ∧
        (spec.split i a).1 = d) := by
  unfold push at h
  split at h
  · exact Or.inl h
  · rename_i he
    obtain ⟨hn,hr⟩ := not_or.mp he
    dsimp only at h
    cases e : m.classify s (m.query i) <;> rw [e] at h <;> try exact Or.inl h
    rename_i cursor
    change Function.update s.links (spec.split i a).1 (some cursor) d = some x at h
    by_cases hd : (spec.split i a).1 = d
    · rw [← hd, Function.update_self] at h
      exact Or.inr ⟨hn,not_not.mp hr,congrArg Op.link (Option.some.inj h),hd⟩
    · rw [Function.update_of_ne (Ne.symm hd)] at h
      exact Or.inl h

theorem link_prior (w : Tape A) (l : List I) {d : Digest} {x : Pending}
    (h : (m.state w l).links d = some x) :
    ∃ j ∈ l, (spec.code j).isRaw ∧
      ((m.state w l).record j).op = .link x ∧ ((m.state w l).record j).output = d := by
  induction l using List.reverseRecOn with
  | nil => simp [state,history,blank,tracePrefix] at h
  | append_singleton l i ih =>
    rw [state_next] at h ⊢
    rcases m.push_link _ _ _ h with h | ⟨hn,hr,ho,hd⟩
    · obtain ⟨j,hj,hraw,he,hout⟩ := ih h
      refine ⟨j,List.mem_append_left _ hj,hraw,?_⟩
      rw [m.push_keep _ _ _ _ ((m.seen_iff w _ _).mpr ⟨hj,hraw⟩)]
      exact ⟨he,hout⟩
    · refine ⟨i,List.mem_append_right _ (List.mem_singleton_self _),hr,?_⟩
      rw [m.push_fresh _ _ _ hn hr]
      exact ⟨ho,hd⟩

theorem first_wrapper (w : Tape A) {i : I} {b : Bool} {d : Digest} (hi : i ∈ calls p w)
    (hr : (spec.code i).isRaw) (h : (m.entry w i).op = .wrapper b d) :
    ∃ j ∈ earlier (calls p w) i, (spec.code j).isRaw ∧
      (m.entry w j).op = .link (.wrapper b d) ∧ (m.entry w j).output = (m.query i).state := by
  rw [entry,state_first _ _ _ hi hr] at h
  have hlink : (m.state w (earlier (calls p w) i)).links (m.query i).state =
      some (.wrapper b d) := m.wrap_origin h
  obtain ⟨j,hj,raw,ho,hout⟩ := m.link_prior w _ hlink
  refine ⟨j,hj,raw,?_⟩
  rw [← m.prefix_entry w hj raw]
  exact ⟨ho,hout⟩

end Machine

def Op.children (o : Op) : Option Block :=
  match o with
  | .node _ v => some v
  | .wrapper _ top => some (top,top)
  | _ => none

namespace Machine
variable (m : Machine spec p)

theorem slot_prior (w : Tape A) {i : I} {a : Addr} {v : Block} (hi : i ∈ calls p w)
    (hr : (spec.code i).isRaw) (hf : (m.entry w i).op.final m.compact = some a)
    (hc : (m.entry w i).op.children = some v) :
    ∃ j, (j = i ∨ j ∈ earlier (calls p w) i) ∧ (spec.code j).isRaw ∧
      (m.entry w j).op.slot m.compact = some (a,v) := by
  cases e : (m.entry w i).op <;> rw [e] at hf hc <;> cases hc
  · cases hf
    exact ⟨i,.inl rfl,hr,by rw [e];rfl⟩
  · cases hf
    obtain ⟨j,hj,raw,ho,_⟩ := m.first_wrapper w hi hr e
    exact ⟨j,.inr hj,raw,by rw [ho];rfl⟩

end Machine
end RationalSwitch.Merkle
