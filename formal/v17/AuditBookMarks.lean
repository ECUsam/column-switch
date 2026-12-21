import AuditBook

/-! A registration can spend a past first-use slot or a unit already
paid on the debit tape. The transition writes precisely this batch.
The induction includes a final batch with no subsequent tree read. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditBookMarks
open TreeMachine TreeProgram TreeSpent AuditBook
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

variable {X H S B D E : Type} {t : ℕ} (A : Plan X H S B D t)

structure Record where
  spent : H → Finset (Fin t ⊕ ℕ)
  empty : ∀ x, spent (A.init x) = ∅
  once : ∀ h, (marks A h).Nodup
  fresh : ∀ h i, i ∈ marks A h → i ∉ spent h
  update : ∀ h d, (A.ask h).isSome → spent (A.next h d) = spent h ∪ (marks A h).toFinset

variable (a : Record A)

def book : Book A where
  spent := a.spent
  once := a.once
  fresh := a.fresh
  keep h d e := by rw [a.update h d e]

variable (w : Tape X D t) (pay : Fin t → Ticket E t)
    (stream : Fin t → Prop)

/-- The clock of a state is the number of available debit slots when
it emits its batch. Every live read has a unique tagged slot. -/
structure Schedule where
  clock : ℕ → ℕ
  capped : ∀ k, clock k ≤ t
  ordered : ∀ k, clock k ≤ clock (k+1)
  ask : ∀ k < t, (query A k (past w k)).isSome →
    ∃ i : Fin t, i.val = clock k ∧ pay i = AuditBook.read k
  issued : ∀ k ≤ count A w, ∀ h, state A k (past w k) = some h →
    ∀ i, Sum.inl i ∈ marks A h → i.val < clock k ∧ stream i
  unit : ∀ k ≤ count A w, ∀ h, state A k (past w k) = some h →
    ∀ j, Sum.inr j ∈ marks A h → j < (extras pay (clock k)).card

variable (b : Schedule A w pay stream)

include b in
theorem reads : ∀ k < (machine A).m w, ∃ i, pay i = AuditBook.read k := by
  intro k hk
  have kt := lt_of_lt_of_le hk (cap A w)
  obtain ⟨i,_,hi⟩ := b.ask k kt ((active A w k kt).mp hk)
  exact ⟨i,hi⟩

include b in
theorem allowed : Allowed A w (univ.filter stream) (extras pay t).card := by
  intro k hk h hs i hi
  cases i with
  | inl j =>
    exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(b.issued k hk h hs j hi).2⟩)
  | inr j =>
    exact inr_mem_disjSum.mpr (mem_range.mpr
      (lt_of_lt_of_le (b.unit k hk h hs j hi) (extras_le pay (b.clock k))))

include a in
theorem spent_le (keys : Finset (Fin t)) (U : ℕ) (ok : Allowed A w keys U)
    (k : ℕ) (hk : k ≤ count A w) (h : H) (hs : state A k (past w k) = some h) :
    a.spent h ∪ (marks A h).toFinset ⊆ keys.disjSum (range U) := by
  induction k generalizing h with
  | zero =>
    change some (A.init w.1.1) = some h at hs
    have eq := Option.some.inj hs
    subst h
    rw [a.empty,empty_union]
    intro i hi
    exact ok 0 hk _ rfl i (List.mem_toFinset.mp hi)
  | succ k ih =>
    intro i hi
    rcases mem_union.mp hi with old | new
    · rw [advance] at hs
      by_cases hq : (query A k (past w k)).isSome
      · rw [ite_eq_left hq] at hs
        cases he : state A k (past w k) with
        | none => simp [he] at hs
        | some x =>
          rw [he,Option.map_some,Option.some.injEq] at hs
          subst h
          have ask : (A.ask x).isSome := by simpa [query,he] using hq
          rw [a.update x _ ask] at old
          exact ih (by omega) x he old
      · simp [hq] at hs
    · exact ok (k+1) hk h hs i (List.mem_toFinset.mp new)

include b in
theorem closed : Closed A (book A a) w (univ.filter stream) (extras pay t).card := by
  exact spent_le A a w _ _ (allowed A w pay stream b) _ le_rfl

end CST2.AuditBookMarks
#print axioms CST2.AuditBookMarks.reads
#print axioms CST2.AuditBookMarks.allowed
#print axioms CST2.AuditBookMarks.spent_le
#print axioms CST2.AuditBookMarks.closed
