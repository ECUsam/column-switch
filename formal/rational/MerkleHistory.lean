import MerkleParser

/-! Coherence of first-use observations in the raw log. Observations use
the prefix rule of the probability proof. The suffix can neither change
a cached record nor move its first timestamp. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle
open Journal Joint Compose

variable {I H R : Type} {A : I → Type} [DecidableEq I]
variable {spec : Layout A} {p : Program A H R}

theorem decomp {l : List I} {j : I} (h : j ∈ l) :
    ∃ t, l = earlier l j ++ j :: t := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases e : i = j
    · subst i
      exact ⟨l,by simp [earlier]⟩
    obtain ⟨t,ht⟩ := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    refine ⟨t,?_⟩
    simpa [earlier,e] using congrArg (List.cons i) ht

namespace Machine
variable (m : Machine spec p)

theorem push_seen (s : Memory I) (i : I) (a : A i) (j : I) :
    j ∈ (m.push s i a).seen ↔ j ∈ s.seen ∨ (j = i ∧ (spec.code i).isRaw) := by
  unfold push
  split
  · rename_i h
    constructor
    · exact Or.inl
    rintro (hj|⟨rfl,hr⟩)
    · exact hj
    · exact h.resolve_right (not_not.mpr hr)
  · rename_i h
    have hr := not_not.mp (not_or.mp h).2
    dsimp only
    split <;> simp [hr,or_comm]

theorem push_keep (s : Memory I) (i : I) (a : A i) (j : I) (hj : j ∈ s.seen) :
    (m.push s i a).record j = s.record j := by
  unfold push
  split
  · rfl
  · rename_i h
    have ne : j ≠ i := by rintro rfl; exact h (Or.inl hj)
    dsimp only
    split <;> simp [ne]

theorem push_fresh (s : Memory I) (i : I) (a : A i)
    (h : i ∉ s.seen) (hr : (spec.code i).isRaw) :
    (m.push s i a).record i =
      ⟨(m.query i).state, m.classify s (m.query i), (spec.split i a).1⟩ := by
  unfold push
  rw [ite_eq_right (not_or.mpr ⟨h,not_not.mpr hr⟩)]
  dsimp only
  split <;> simp

def state (w : Tape A) (l : List I) := m.history (tracePrefix w l)

theorem state_next (w : Tape A) (l : List I) (i : I) :
    m.state w (l ++ [i]) = m.push (m.state w l) i (w i) := by
  simp [state,history,tracePrefix]

theorem seen_iff (w : Tape A) (l : List I) (j : I) :
    j ∈ (m.state w l).seen ↔ j ∈ l ∧ (spec.code j).isRaw := by
  induction l using List.reverseRecOn with
  | nil => simp [state, history, tracePrefix, blank]
  | append_singleton l i ih =>
    rw [state_next, push_seen, ih]
    by_cases e : j = i
    · subst j; simp
    · simp [e]

theorem state_keep (w : Tape A) (l t : List I) {j : I}
    (hj : j ∈ l) (hr : (spec.code j).isRaw) :
    (m.state w (l ++ t)).record j = (m.state w l).record j := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t i ih =>
    rw [← List.append_assoc, state_next, push_keep, ih]
    exact (m.seen_iff w _ j).mpr ⟨List.mem_append_left _ hj,hr⟩

theorem state_first (w : Tape A) (l : List I) {j : I} (hj : j ∈ l) (hr : (spec.code j).isRaw) :
    (m.state w l).record j =
      ⟨(m.query j).state,m.operation (tracePrefix w (earlier l j)) j,spec.word w j⟩ := by
  obtain ⟨t,ht⟩ := decomp hj
  have hh : l = (earlier l j ++ [j]) ++ t := by simpa only [List.append_assoc,
    List.singleton_append] using ht
  conv_lhs => rw [hh]
  rw [state_keep _ _ _ _ (List.mem_append_right _ (List.mem_singleton_self _)) hr, state_next]
  exact m.push_fresh _ _ _ (fun h => (before_ne ((m.seen_iff w _ _).mp h).1) rfl) hr

def entry (w : Tape A) (i : I) := (m.state w (calls p w)).record i

def snapshotAt (w : Tape A) (j : I) := m.snapshot (tracePrefix w (earlier (calls p w) j))

theorem prefix_entry (w : Tape A) {i j : I} (he : j ∈ earlier (calls p w) i)
    (hr : (spec.code j).isRaw) : (m.snapshotAt w i).record j = m.entry w j := by
  change (m.state w (earlier (calls p w) i)).record j = _
  rw [state_first _ _ _ he hr, entry, state_first _ _ _ (first_seen he) hr, Journal.nested he]

theorem prefix_past (w : Tape A) {i j : I} (he : j ∈ earlier (calls p w) i)
    (hr : (spec.code j).isRaw) : j ∈ (m.snapshotAt w i).past := by
  unfold snapshotAt snapshot
  dsimp only [addresses]
  rw [prefix_keys]
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr he,hr⟩

theorem safe (w : Tape A) (nostop : ∀ i, ¬ m.stop w i) {i : I}
    (hi : i ∈ calls p w) (hr : (spec.code i).isRaw) :
    ¬ (m.snapshotAt w i).hazard (m.entry w i).op (m.entry w i).output := by
  rw [entry,state_first _ _ _ hi hr]
  exact fun h => nostop i ⟨hi,hr,h⟩

end Machine
end RationalSwitch.Merkle
