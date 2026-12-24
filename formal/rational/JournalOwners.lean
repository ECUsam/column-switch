import JournalBase

/-! Uniqueness of a regular gate matching a work input. No decision at a
work read depends on an answer returned later in the run. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Journal
open Compose

variable {I : Type} {A : I → Type} [DecidableEq I]
  {s : Layout A} {l : List I} {w : Tape A}
  {i g h j : I} {c d : Digest} {u : Nonce} {b : Bool}

theorem earlier_target (he : h ∈ earlier l g)
    (hm : (s.code h).isGate ∨ (s.code h).isWork)
    (heq : target s w h = s.word w g) : collision s w l g :=
  mem_image.mpr ⟨h, mem_filter.mpr ⟨List.mem_toFinset.mpr he, hm⟩, heq⟩

theorem before_gate (hg : g ∈ l) (kc : s.code g = .gate b)
    (reg : ¬ collision s w l g) (seed : s.word w g = c) :
    g ∈ earlier l (s.work c u) := by
  by_contra bad
  have ne : s.work c u ≠ g := by
    intro e
    have := s.work_code c u
    rw [e, kc] at this
    contradiction
  have he := order hg ne (by
    intro h
    exact reg (earlier_target h (.inr (by rw [s.work_code]; trivial))
      (by rw [seed]; simp [target, s.work_code])))
  exact bad he

theorem unique (_hg : g ∈ l) (hh : h ∈ l)
    (kg : (s.code g).isGate) (kh : (s.code h).isGate)
    (rg : ¬ collision s w l g) (rh : ¬ collision s w l h)
    (eq : s.word w g = s.word w h) : g = h := by
  have same (i : I) (hi : (s.code i).isGate) : target s w i = s.word w i := by
    unfold target
    cases e : s.code i <;> simp [e, Code.isGate] at hi ⊢
  by_contra ne
  have he : g ∉ earlier l h :=
    fun e => rh (earlier_target e (.inl kg) ((same g kg).trans eq))
  exact rg (earlier_target (order hh ne he) (.inl kh) ((same h kh).trans eq.symm))

theorem gate_eq (hg : g ∈ l) (kc : s.code g = .gate b)
    (reg : ¬ collision s w l g) (seed : s.word w g = c) :
    gate s w l (s.work c u) = b := by
  have eq : target s w (s.work c u) = c := by simp [target, s.work_code]
  unfold gate
  cases b
  · apply decide_eq_false
    rintro ⟨h, he, hk, hv, hn⟩
    have same := unique hg (first_seen he) (by rw [kc]; trivial)
      (by rw [hk]; trivial) reg hn (seed.trans (hv.trans eq).symm)
    rw [same, hk] at kc
    simp at kc
  · exact decide_eq_true ⟨g, before_gate hg kc reg seed, kc, seed.trans eq.symm, reg⟩

theorem regular_ticket (hg : g ∈ earlier l j) (kc : s.code j = .post g c u d)
    (reg : ¬ collision s w l g) :
    ticket s w l j = s.work c u := by
  simp [ticket, route, kc, reg, hg]

theorem repeated_ticket (hg : g ∈ earlier l j) (hw : s.work c u ∈ earlier l j)
    (kc : s.code j = .post g c u d) (rep : collision s w l g) :
    ticket s w l j = g := by
  simp [ticket, kc, rep, hg, hw]

theorem regular_paid : Set.MapsTo (book s w l).ticket
    (book s w l).regular (book s w l).success := by
  intro j hj
  obtain ⟨_, g, ⟨c, u, d, b, kj, kg, hg, hw, seed, ans, ok⟩, reg⟩ :=
    mem_filter.mp hj
  change ticket s w l j ∈ (book s w l).success
  rw [regular_ticket hg kj reg]
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr (first_seen hw), ?_, ?_⟩
  · rw [s.work_code]
    trivial
  · rw [gate_eq (first_seen hg) kg reg seed, ans]
    exact ok

theorem regular_unique : Set.InjOn (book s w l).ticket (book s w l).regular := by
  intro j hj i hi eq
  obtain ⟨_, g, ⟨c, u, d, b, kj, kg, hg, _, seed, ans, _⟩, reg⟩ :=
    mem_filter.mp hj
  obtain ⟨_, h, ⟨c', u', d', b', ki, kh, hh, _, seed', ans', _⟩, reg'⟩ :=
    mem_filter.mp hi
  change ticket s w l j = ticket s w l i at eq
  rw [regular_ticket hg kj reg, regular_ticket hh ki reg'] at eq
  have e := congrArg s.code eq
  rw [s.work_code, s.work_code] at e
  obtain ⟨rfl, rfl⟩ := Code.work.inj e
  have he := unique (first_seen hg) (first_seen hh) (by rw [kg]; trivial)
    (by rw [kh]; trivial) reg reg' (seed.trans seed'.symm)
  have hd := ans.symm.trans ans'
  rw [← he, ← hd] at ki
  exact s.receipt j i g c u d kj ki

theorem repeat_paid : Set.MapsTo (book s w l).ticket
    (book s w l).repeated (book s w l).irregular := by
  intro j hj
  obtain ⟨_, g, ⟨c, u, d, b, kj, kg, hg, hw, _, _, _⟩, rep⟩ := mem_filter.mp hj
  change ticket s w l j ∈ (book s w l).irregular
  rw [repeated_ticket hg hw kj rep]
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr (first_seen hg), by rw [kg]; trivial, rep⟩

theorem repeat_unique : Set.InjOn (fun j => ((book s w l).ticket j, (book s w l).nonce j))
    (book s w l).repeated := by
  intro j hj i hi eq
  obtain ⟨_, g, ⟨c, u, d, b, kj, kg, hg, hw, seed, ans, _⟩, rep⟩ := mem_filter.mp hj
  obtain ⟨_, h, ⟨c', u', d', b', ki, kh, hh, hw', seed', ans', _⟩, rep'⟩ :=
    mem_filter.mp hi
  change (ticket s w l j, nonce s j) = (ticket s w l i, nonce s i) at eq
  rw [repeated_ticket hg hw kj rep, repeated_ticket hh hw' ki rep'] at eq
  have hh' := Prod.mk.inj eq
  simp only [nonce, kj, ki] at hh'
  obtain ⟨rfl, rfl⟩ := hh'
  have hc := seed.symm.trans seed'
  rw [← hc] at ans' ki
  have hd := ans.symm.trans ans'
  rw [← hd] at ki
  exact s.receipt j i g c u d kj ki

end RationalSwitch.Journal
