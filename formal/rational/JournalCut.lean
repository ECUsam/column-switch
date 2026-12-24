import Journal

/-! Canonical stop before the first unchargeable operation.
Only new addresses consume work. Work finals cannot be used before the
matching first compression block. Runs respecting both rules are unchanged,
including their entire query list, repeated reads, and result. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Journal
open Compose

variable {I H R : Type} {A : I → Type} [DecidableEq I] (s : Layout A)

def Safe (known : Finset I) (l : List I) :=
  ∀ i ∈ l, (s.code i).isWork → s.prefix i ∈ known ∨ s.prefix i ∈ earlier l i

theorem safe_cons (known : Finset I) (i : I) (l : List I) :
    Safe s known (i :: l) ↔
      ((s.code i).isWork → s.prefix i ∈ known) ∧ Safe s (insert i known) l := by
  constructor
  · intro h
    have hp (hw : (s.code i).isWork) : s.prefix i ∈ known := by
      have q := h i List.mem_cons_self hw
      simpa [earlier] using q
    refine ⟨hp, ?_⟩
    intro j hj hw
    by_cases e : i = j
    · subst j
      exact Or.inl (mem_insert_of_mem (hp hw))
    have q := h j (List.mem_cons_of_mem _ hj) hw
    simp [earlier, e] at q ⊢
    tauto
  · rintro ⟨head, tail⟩ j hj hw
    by_cases e : i = j
    · subst j
      exact Or.inl (head hw)
    have q := tail j ((List.mem_cons.mp hj).resolve_left (Ne.symm e)) hw
    simp [earlier, e] at q ⊢
    tauto

theorem charge_cons (known : Finset I) (i : I) (l : List I) :
    known ∪ (i :: l).toFinset = insert i known ∪ l.toFinset := by
  ext j
  simp

def enforce (t : ℚ) (halt : R) (p : Joint.Program A H R)
    (known : Finset I) : Joint.Program A H R :=
  match p with
  | .done r => .done r
  | .ask i h next =>
    if ((s.code i).isWork → s.prefix i ∈ known) ∧ ((insert i known).card : ℚ) ≤ t
    then .ask i h (fun a => enforce t halt (next a) (insert i known))
    else .done halt

variable (t : ℚ) (halt : R) (p : Joint.Program A H R)

theorem respects (w : Tape A) (known : Finset I) (hk : (known.card : ℚ) ≤ t) :
    Safe s known (calls (enforce s t halt p known) w) ∧
    ((known ∪ (calls (enforce s t halt p known) w).toFinset).card : ℚ) ≤ t := by
  induction p generalizing known with
  | done => simp [enforce, calls, Safe, hk]
  | ask i h next ih =>
    rw [enforce]
    split
    · rename_i ok
      have fact := ih (w i) (insert i known) ok.2
      rw [calls, safe_cons, charge_cons]
      exact ⟨⟨ok.1, fact.1⟩, fact.2⟩
    · simp [calls, Safe, hk]

theorem unchanged (w : Tape A) (known : Finset I)
    (h : Safe s known (calls p w))
    (ht : ((known ∪ (calls p w).toFinset).card : ℚ) ≤ t) :
    calls (enforce s t halt p known) w = calls p w ∧
    (enforce s t halt p known).run w = p.run w := by
  induction p generalizing known with
  | done => exact ⟨rfl, rfl⟩
  | ask i hstep next ih =>
    rw [calls, safe_cons] at h
    rw [calls, charge_cons] at ht
    have ok : ((insert i known).card : ℚ) ≤ t :=
      (Nat.cast_le.mpr (card_le_card subset_union_left)).trans ht
    have fact := ih (w i) (insert i known) h.2 ht
    rw [enforce, ite_eq_left ⟨h.1, ok⟩, calls]
    change _ = i :: calls (next (w i)) w ∧ _
    exact ⟨congrArg (List.cons i) fact.1, fact.2⟩

def stopped : Joint.Program A H R := enforce s t halt p ∅

theorem stopped_ordered (ht : 0 ≤ t) : Ordered s (stopped s t halt p) := by
  intro w i c u mem kc
  have good := (respects s t halt p w ∅ (by simpa using ht)).1
  have k := good i mem (by rw [kc]; trivial)
  simpa [stopped, Layout.prefix, kc] using k

theorem stopped_cost (ht : 0 ≤ t) (w : Tape A) : cost s (stopped s t halt p) w ≤ t := by
  rw [budget]
  have h := (respects s t halt p w ∅ (by simpa using ht)).2
  simpa [stopped] using h

theorem stopped_valid (ht : 0 ≤ t) (w : Tape A) :
    (log s (stopped s t halt p) w).Valid t :=
  valid s _ (stopped_ordered s t halt p ht) (stopped_cost s t halt p ht) w

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
theorem stopped_gates (ht : 0 ≤ t) : Decisions (log s (stopped s t halt p)) t :=
  decisions s _ (stopped_cost s t halt p ht)

end RationalSwitch.Journal
