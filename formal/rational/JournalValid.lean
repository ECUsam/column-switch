import JournalOwners

open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Journal
open Compose

variable {I H R : Type} {A : I → Type} [DecidableEq I]
  (s : Layout A) (p : Joint.Program A H R)

theorem raw_prefix (ord : Ordered s p) (w : Tape A) :
    Set.MapsTo (log s p w).workPrefix (log s p w).work (log s p w).raw := by
  intro i hi
  obtain ⟨mem, h⟩ := mem_filter.mp hi
  change s.prefix i ∈ (log s p w).raw
  cases e : s.code i <;> simp only [e, Code.isWork] at h
  rename_i c u
  have seen := first_seen (ord w i c u (List.mem_toFinset.mp mem) e)
  simp only [Layout.prefix, e]
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr seen, by rw [s.start_code]; trivial⟩

theorem prefix_inj (w : Tape A) : Set.InjOn (log s p w).workPrefix (log s p w).work := by
  intro i hi j hj e
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  apply s.canonical i j a
  change s.prefix i = s.prefix j at e
  cases ai : s.code i <;> simp only [ai, Code.isWork] at a
  cases bj : s.code j <;> simp only [bj, Code.isWork] at b
  simp only [Layout.prefix, ai, bj] at e
  have d := congrArg s.code e
  rw [s.start_code, s.start_code] at d
  obtain ⟨rfl, rfl⟩ := Code.start.inj d
  rfl

theorem valid {t : ℚ} (ord : Ordered s p)
    (ht : ∀ w, cost s p w ≤ t) (w : Tape A) : (log s p w).Valid t := by
  refine ⟨ht w, raw_prefix s p ord w, prefix_inj s p w, ?_, ?_, ?_,
    regular_paid, regular_unique, ?_, repeat_paid, repeat_unique, ?_, ?_⟩
  · intro i hi
    obtain ⟨mem, key⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem, Or.inl key⟩
  · exact fun _ _ _ _ e => e
  · intro i _
    exact le_of_eq (Nat.cast_add _ _)
  · intro i hi
    obtain ⟨mem, work, _⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem, work⟩
  · intro i hi
    obtain ⟨mem, gate, _⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨mem, ?_⟩
    cases e : s.code i <;> simp [e, Code.isGate, Code.isKey] at gate ⊢
  · intro i hi
    obtain ⟨mem, g, c, u, d, hk, _⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem, by rw [hk]; trivial⟩

omit [DecidableEq I] in
/-- All four categories partition the distinct chronological addresses.
Consequently repeated cache hits never cost another unit. -/
theorem partitionCost (S : Finset I) :
    (S.filter fun i => (s.code i).isRaw).card +
    (S.filter fun i => (s.code i).isWork).card +
    (S.filter fun i => (s.code i).isPerm).card +
    (S.filter fun i => s.code i = .external).card = S.card := by
  have form (P : I → Prop) :
      (S.filter P).card = ∑ i ∈ S, if P i then (1:ℕ) else 0 := by simp
  calc
    _ = ∑ i ∈ S, (1:ℕ) := by
      simp only [form, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases e : s.code i <;> simp [Code.isRaw, Code.isWork, Code.isPerm, Code.isKey]
    _ = _ := by simp

theorem budget (w : Tape A) : cost s p w = ((calls p w).toFinset.card : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (partitionCost s (calls p w).toFinset)
  simp only [Nat.cast_add] at h
  exact h

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem authorized {w : Tape A} {j g : I} {c d : Digest} {u : Nonce} {b : Bool}
    (seen : j ∈ calls p w) (id : s.code j = .post g c u d) (key : s.code g = .gate b)
    (hc : (s.draw g).read (w g) = c)
    (hd : (s.draw (s.work c u)).read (w (s.work c u)) = d)
    (ok : s.low d < cut b) :
    (log s p w).authorized j b := by
  let l := calls p w
  change s.word w g = c at hc
  change s.word w (s.work c u) = d at hd
  by_cases known : g ∈ earlier l j ∧ s.work c u ∈ earlier l j
  · have paid : legal s w l j g := ⟨c, u, d, b, id, key, known.1, known.2, hc, hd, ok⟩
    by_cases hit : collision s w l g
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨List.mem_toFinset.mpr seen, g, paid, hit⟩))
    · refine Or.inl ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr seen, g, paid, hit⟩, ?_⟩
      change gate s w l (ticket s w l j) = b
      rw [regular_ticket known.1 id hit]
      exact gate_eq (first_seen known.1) key hit hc
  · refine Or.inr (Or.inr ⟨mem_filter.mpr
      ⟨List.mem_toFinset.mpr seen, g, c, u, d, id, not_and_or.mp known⟩, ?_⟩)
    change decide (s.word w (route s l j) = guessWord s l j) = true
    apply decide_eq_true
    by_cases hg : g ∈ earlier l j <;> simp [route, guessWord, id, hg, hc, hd]

end RationalSwitch.Journal
