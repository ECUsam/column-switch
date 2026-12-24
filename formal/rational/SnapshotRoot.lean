import MerkleCausal

/-! Select the *earliest* registration for each pair of tree flag and root.
A successful lookup means there is an authenticated path in the full log.
Conversely, on every branch without a parser stop, every authenticated
path of a registered tree is present in this one snapshot. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Snapshot
open Journal Joint Compose Merkle
variable {I H R : Type} {A : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} {p : Program A H R}
variable (m : Machine spec p)

def marked (t : Bool) (d : Digest) (i : I) :=
  ((spec.code i).isKey ∨ spec.code i = .external) ∧ m.roots i t = some d

def first (t : Bool) (d : Digest) (l : List I) : Option I :=
  l.find? (fun i => decide (marked m t d i))

omit [DecidableEq I] in
theorem first_none {t : Bool} {d : Digest} {l : List I} :
    first m t d l = none ↔ ∀ u ∈ l, ¬ marked m t d u := by
  simp [first, List.find?_eq_none]

theorem first_some {u : I} {t : Bool} {d : Digest} {l : List I} :
    first m t d l = some u ↔
    (u ∈ l ∧ marked m t d u) ∧ ∀ j ∈ earlier l u, ¬ marked m t d j := by
  induction l with
  | nil => simp [first]
  | cons i l ih =>
    by_cases eq : i = u
    · subst i
      by_cases h : marked m t d u
      · simp [first, earlier, h]
      simp [first, earlier, h]
      intro hfind
      exact h (ih.mp hfind).1.2
    by_cases h : marked m t d i
    · simp [first, earlier, h, eq, Ne.symm eq]
    unfold first at ih
    simp [first, earlier, h, eq, Ne.symm eq, ih]

theorem first_before {w : Tape A} {t : Bool} {d : Digest} {u : I}
    (reg : m.registered w u t d) :
    ∃ j, first m t d (calls p w) = some j ∧ (j = u ∨ j ∈ earlier (calls p w) u) := by
  cases h : first m t d (calls p w) with
  | none => exact False.elim ((first_none m).mp h u reg.1 reg.2)
  | some j =>
    refine ⟨j,rfl,?_⟩
    by_cases e : j = u
    · exact Or.inl e
    exact Or.inr (Journal.order ((first_some m).mp h).1.1 (Ne.symm e)
      (fun prev => ((first_some m).mp h).2 u prev reg.2))

def lookup (w : Tape A) (t : Bool) (d : Digest) (pos : ℕ) :=
  (first m t d (calls p w)).bind fun u => m.recover w u t d pos

theorem lookup_exact {w : Tape A} {t : Bool} {d : Digest} {u : I}
    {pos : ℕ} {xs : List Block}
    (ns : ∀ i, ¬ m.stop w i) (reg : m.registered w u t d)
    (path : Opened m.compact t d (Journal.log spec p w).raw (m.entry w) pos xs) :
    lookup m w t d pos = some xs := by
  obtain ⟨j,hj,_⟩ := first_before m reg
  rw [lookup,hj]
  exact m.recover_exact ns ((first_some m).mp hj).1 path

omit [DecidableEq I] in
theorem reach_extend {c t : Bool} {d g : Digest} {a : Addr}
    {s s' : Finset I} {f f' : I → Entry}
    (inc : ∀ i ∈ s, i ∈ s' ∧ f i = f' i) (r : Reach c t d s f a g) :
    Reach c t d s' f' a g := by
  induction r with
  | first => exact .first
  | @child a g i v ht _ hi sealed slot ih =>
    obtain ⟨mem,eq⟩ := inc i hi
    rw [eq] at sealed slot
    exact .child ht ih mem sealed slot

theorem lookup_path {w : Tape A} {t : Bool} {d : Digest} {pos : ℕ} {xs : List Block}
    (got : lookup m w t d pos = some xs) :
    (∃ u, m.registered w u t d) ∧
      Opened m.compact t d (Journal.log spec p w).raw (m.entry w) pos xs := by
  unfold lookup at got
  cases h : first m t d (calls p w) with
  | none => simp [h] at got
  | some j =>
    refine ⟨⟨j,((first_some m).mp h).1⟩,?_⟩
    have inc (i : I) (hi : i ∈ (m.snapshotAt w j).past) :
        i ∈ (Journal.log spec p w).raw ∧ (m.snapshotAt w j).record i = m.entry w i := by
      unfold Machine.snapshotAt Machine.snapshot at hi
      dsimp only [Machine.addresses] at hi
      rw [prefix_keys] at hi
      obtain ⟨hm,hr⟩ := mem_filter.mp hi
      have prev := List.mem_toFinset.mp hm
      exact ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr (first_seen prev),hr⟩,m.prefix_entry w prev hr⟩
    rw [h, Option.bind_some] at got
    unfold Machine.recover at got
    dsimp only at got
    split at got
    · rename_i x
      obtain ⟨i,hi,r,leaf⟩ := Classical.choose_spec x
      obtain ⟨hm,he⟩ := inc i hi
      rw [he] at r leaf
      exact ⟨i,hm,reach_extend inc r,leaf.trans (congrArg _ (Option.some.inj got))⟩
    contradiction

theorem lookup_update {w : Tape A} {t : Bool} {d : Digest} {i u : I}
    (hu : u = i ∨ u ∈ earlier (calls p w) i) (reg : m.registered w u t d)
    (a : A i) :
    lookup m (Function.update w i a) t d = lookup m w t d := by
  obtain ⟨j,hj,prev⟩ := first_before m reg
  have earlier' : j = i ∨ j ∈ earlier (calls p w) i := by
    rcases prev with rfl | prev
    · exact hu
    rcases hu with rfl | hu
    · exact Or.inr prev
    exact Or.inr ((first_iff _ _ _).mpr
      (lt_trans ((first_iff _ _ _).mp prev) ((first_iff _ _ _).mp hu)))
  have eq := trace_update_before p w i a earlier'
  have ts : earlier (calls p (Function.update w i a)) j = earlier (calls p w) j := by
    rcases earlier' with rfl | h
    · exact (adaptive p w _ a).1
    have seen : j ∈ earlier (calls p (Function.update w i a)) i := by
      rw [(adaptive p w i a).1]
      exact h
    rw [← Journal.nested seen, (adaptive p w i a).1, Journal.nested h]
  obtain ⟨r,pre⟩ := (first_some m).mp hj
  have hj' : first m t d (calls p (Function.update w i a)) = some j := by
    apply (first_some m).mpr
    rw [ts]
    exact ⟨m.registered_update earlier' r a,pre⟩
  funext x
  rw [lookup, lookup, hj', hj]
  exact m.recover_prefix eq t d x

end RationalSwitch.Snapshot
