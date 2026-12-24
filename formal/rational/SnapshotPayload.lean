import SnapshotEndian

/-! Leaf provenance. Every word decoded from an authenticated leaf
is read from an actual raw block before registration, in the precise
byte order of the paper. A branch may use cached paths. -/
noncomputable section
open Finset
open scoped Classical
namespace RationalSwitch.Snapshot
open Journal Joint Compose Merkle
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {I H R : Type} {A : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} {p : Program A H R} (m : Machine spec p)

def sourced (js : List I) (data : List Block) :=
  ∀ b ∈ data, ∃ i ∈ js, (spec.code i).isRaw ∧ b = pair (m.query i).block

omit [DecidableEq I] in
theorem source_next {js : List I} {data : List Block} {i : I}
    (hr : (spec.code i).isRaw) (h : sourced m js data) :
    sourced m (js ++ [i]) (pair (m.query i).block :: data) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨i,List.mem_append_right _ (List.mem_singleton_self _),hr,rfl⟩
  obtain ⟨j,hj,raw,eq⟩ := h b hb
  exact ⟨j,List.mem_append_left _ hj,raw,eq⟩

omit [DecidableEq I] in
theorem link_leaf {s : Memory I} {i : I} {a : Addr} {xs : List Block}
    (h : m.classify s (m.query i) = .link (.leaf a xs)) :
    ∃ old, xs = pair (m.query i).block :: old ∧
      (old = [] ∨ s.links (m.query i).state = some (.leaf a old)) := by
  unfold Machine.classify at h
  split at h
  · unfold atIV at h
    dsimp only at h
    split_ifs at h <;> cases h
  split at h
  · dsimp only at h
    split at h
    · cases h; exact ⟨[],rfl,Or.inl rfl⟩
    · cases h
  cases e : s.links (m.query i).state with
  | none => simp [e] at h
  | some cursor =>
    rw [e] at h
    cases cursor with
    | leaf a data =>
      simp only [resume] at h
      by_cases hl : data.length + 1 = (if a.tail then 6 else 4)
      · rw [ite_eq_left hl] at h
        cases h
      · rw [ite_eq_right hl] at h
        cases h
        exact ⟨data,rfl,Or.inr rfl⟩
    | work c u => simp only [resume] at h; split at h <;> cases h
    | wrapper b d => simp only [resume] at h; split at h <;> cases h

omit [DecidableEq I] in
theorem end_leaf {s : Memory I} {i : I} {a : Addr} {xs : List Block}
    (h : m.classify s (m.query i) = .leaf a xs) :
    xs.length = (if a.tail then 6 else 4) ∧
      ∃ old, xs = pair (m.query i).block :: old ∧ s.links (m.query i).state = some (.leaf a old) := by
  unfold Machine.classify at h
  split at h
  · unfold atIV at h
    dsimp only at h
    split_ifs at h
  split at h
  · dsimp only at h
    split at h <;> cases h
  cases e : s.links (m.query i).state with
  | none => simp [e] at h
  | some cursor =>
    rw [e] at h
    cases cursor with
    | leaf a data =>
      simp only [resume] at h
      by_cases hl : data.length + 1 = (if a.tail then 6 else 4)
      · rw [ite_eq_left hl] at h
        cases h
        exact ⟨hl,data,rfl,rfl⟩
      · rw [ite_eq_right hl] at h
        cases h
    | work c u => simp only [resume] at h; split at h <;> cases h
    | wrapper b d => simp only [resume] at h; split at h <;> cases h

theorem source_link (w : Tape A) (js : List I) {d : Digest} {a : Addr} {xs : List Block}
    (hx : (m.state w js).links d = some (.leaf a xs)) : sourced m js xs := by
  induction js using List.reverseRecOn generalizing d xs with
  | nil => simp [Machine.state,Machine.history,blank,tracePrefix] at hx
  | append_singleton js i ih =>
    rw [m.state_next] at hx
    rcases m.push_link _ _ _ hx with latter | ⟨_,hr,hop,_⟩
    · intro b hb
      obtain ⟨j,hj,raw,eq⟩ := ih latter b hb
      exact ⟨j,List.mem_append_left _ hj,raw,eq⟩
    obtain ⟨old,rfl,left⟩ := link_leaf m hop
    apply source_next m hr
    rcases left with rfl | hl
    · simp [sourced]
    exact ih hl

theorem source_leaf (w : Tape A) (js : List I) {i : I} {a : Addr} {xs : List Block}
    (hi : i ∈ js) (hr : (spec.code i).isRaw)
    (hop : ((m.state w js).record i).op = .leaf a xs) :
    xs.length = (if a.tail then 6 else 4) ∧ sourced m js xs := by
  rw [m.state_first _ _ hi hr] at hop
  obtain ⟨hl,old,rfl,prev⟩ := end_leaf m (i := i) (s := m.state w (earlier js i)) hop
  refine ⟨hl,?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨i,hi,hr,rfl⟩
  obtain ⟨j,hj,rj,eq⟩ := source_link m w _ prev b hb
  exact ⟨j,first_seen hj,rj,eq⟩

theorem source_lookup {w : Tape A} {t : Bool} {d : Digest} {pos : ℕ} {xs : List Block}
    (got : lookup m w t d pos = some xs) :
    ∃ u, first m t d (calls p w) = some u ∧ xs.length = (if t then 6 else 4) ∧
      sourced m (earlier (calls p w) u) xs := by
  unfold lookup at got
  cases h : first m t d (calls p w) with
  | none => simp [h] at got
  | some u =>
    refine ⟨u,rfl,?_⟩
    rw [h, Option.bind_some] at got
    unfold Machine.recover at got
    dsimp only at got
    split at got
    · rename_i x
      obtain ⟨i,hi,_,leaf⟩ := Classical.choose_spec x
      rw [Option.some.inj got] at leaf
      unfold Machine.snapshotAt Machine.snapshot at hi
      dsimp only [Machine.addresses] at hi
      rw [prefix_keys] at hi
      obtain ⟨mem,hr⟩ := mem_filter.mp hi
      exact source_leaf m w _ (List.mem_toFinset.mp mem) hr leaf
    contradiction

theorem lookup_word {w : Tape A} {t : Bool} {d : Digest} {pos j : ℕ} {xs : List Block}
    (got : lookup m w t d pos = some xs) (hj : j < (if t then 96 else 64)) :
    ∃ u, first m t d (calls p w) = some u ∧ ∃ i ∈ earlier (calls p w) u,
      (spec.code i).isRaw ∧ unpack xs j = wordLE (m.query i).block (4 * (j % 16)) 4 := by
  obtain ⟨u,hu,hl,hs⟩ := source_lookup m got
  have h : j / 16 < xs.reverse.length := by
    rw [List.length_reverse, hl]
    cases t <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hj ⊢ <;> omega
  have eq := List.getElem?_eq_getElem h
  obtain ⟨i,hi,hr,raw⟩ := hs _ (List.mem_reverse.mp (List.getElem_mem h))
  rw [raw] at eq
  exact ⟨u,hu,i,hi,hr,unpack_pair _ _ _ eq⟩

theorem authenticated_words {w : Tape A} {t : Bool} {d : Digest} {pos : ℕ}
    {Y : Type} {decode : List Block → Option Y} {y : Y}
    (ns : ∀ i, ¬ m.stop w i) (auth : authenticated m w t d pos decode y) :
    ∃ u, first m t d (calls p w) = some u ∧ ∃ xs, decode xs = some y ∧
      xs.length = (if t then 6 else 4) ∧ ∀ j < (if t then 96 else 64),
        ∃ i ∈ earlier (calls p w) u, (spec.code i).isRaw ∧
          unpack xs j = wordLE (m.query i).block (4 * (j % 16)) 4 := by
  obtain ⟨⟨i,reg⟩,xs,path,ok⟩ := auth
  have got := lookup_exact m ns reg path
  obtain ⟨u,hu,hl,_⟩ := source_lookup m got
  refine ⟨u,hu,xs,ok,hl,?_⟩
  intro j hj
  obtain ⟨v,hv,rest⟩ := lookup_word m got hj
  rw [Option.some.inj (hu.symm.trans hv)]
  exact rest

end RationalSwitch.Snapshot
