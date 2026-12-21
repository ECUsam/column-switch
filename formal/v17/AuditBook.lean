import TreeSpent

/-! A single debit tape for the four charged operations. A tree read
is indexed by its read number, and a permutation insertion by its edge.
An external unit carries its own slot. The last summand permits idle
steps. No global bound on the sum of the four costs is assumed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.AuditBook
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

variable {E : Type} {t : ℕ}

abbrev Ticket (E : Type) (t : ℕ) := (ℕ ⊕ E) ⊕ (Fin t ⊕ (Fin t ⊕ Unit))
def read (k : ℕ) : Ticket E t := .inl (.inl k)
def insertEdge (e : E) : Ticket E t := .inl (.inr e)
def external (i : Fin t) : Ticket E t := .inr (.inl i)
def grind (i : Fin t) : Ticket E t := .inr (.inr (.inl i))
def idle : Ticket E t := .inr (.inr (.inr ()))

variable (pay : Fin t → Ticket E t)
def extras (n : ℕ) : Finset (Fin t) :=
  univ.filter fun i => i.val < n ∧ pay i = external i

theorem extras_le (n : ℕ) : (extras pay n).card ≤ (extras pay t).card := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,i.isLt,(mem_filter.mp hi).2.2⟩

/-- Inserting an already present edge is free. Every genuinely new
edge must be paid by that step, and past edges persist. -/
structure History (G : Finset E) where
  atStep : ℕ → Finset E
  start : atStep 0 = ∅
  stay : ∀ k < t, atStep k ⊆ atStep (k+1)
  add : ∀ i : Fin t, ∀ e ∈ atStep (i.val+1), e ∉ atStep i.val → pay i = insertEdge e
  finish : atStep t = G

variable {G : Finset E}
theorem earlier (h : History pay G) {k : ℕ} (hk : k ≤ t) : h.atStep k ⊆ G := by
  have step (n : ℕ) (kn : k ≤ n) (nt : n ≤ t) : h.atStep k ⊆ h.atStep n := by
    induction kn with
    | refl => exact fun _ he => he
    | step _ ih => exact Subset.trans (ih (by omega)) (h.stay _ nt)
  have hh := step t hk le_rfl
  rw [h.finish] at hh
  exact hh

theorem paid (h : History pay G) (e : E) (he : e ∈ G) :
    ∃ i : Fin t, pay i = insertEdge e := by
  have step (n : ℕ) (nt : n ≤ t) (en : e ∈ h.atStep n) :
      ∃ i : Fin t, pay i = insertEdge e := by
    induction n with
    | zero => simp [h.start] at en
    | succ n ih =>
      by_cases old : e ∈ h.atStep n
      · exact ih (by omega) old
      · exact ⟨⟨n,nt⟩, h.add ⟨n,nt⟩ e en old⟩
  exact step t le_rfl (by rw [h.finish]; exact he)

/-- Distinct charge classes are disjoint even for an adaptive trace. -/
theorem budget (m : ℕ) (W : Finset (Fin t)) (h : History pay G)
    (tree : ∀ k < m, ∃ i, pay i = read k)
    (work : ∀ i ∈ W, pay i = grind i) :
    m + G.card + (extras pay t).card + W.card ≤ t := by
  let charged : Finset (Ticket E t) :=
    ((range m).disjSum G).disjSum ((extras pay t).disjSum (W.disjSum ∅))
  have incl : charged ⊆ univ.image pay := by
    intro a ha
    apply mem_image.mpr
    rcases a with (k | e) | (i | (i | u))
    · obtain ⟨i,hi⟩ := tree k (mem_range.mp (inl_mem_disjSum.mp (inl_mem_disjSum.mp ha)))
      exact ⟨i,mem_univ _,hi⟩
    · obtain ⟨i,hi⟩ := paid pay h e (inr_mem_disjSum.mp (inl_mem_disjSum.mp ha))
      exact ⟨i,mem_univ _,hi⟩
    · exact ⟨i,mem_univ _,(mem_filter.mp (inl_mem_disjSum.mp (inr_mem_disjSum.mp ha))).2.2⟩
    · exact ⟨i,mem_univ _,work i
        (inl_mem_disjSum.mp (inr_mem_disjSum.mp (inr_mem_disjSum.mp ha)))⟩
    · simp [charged] at ha
  calc
    _ = charged.card := by simp [charged,card_disjSum,Nat.add_assoc]
    _ ≤ (univ.image pay).card := card_le_card incl
    _ ≤ (univ : Finset (Fin t)).card := card_image_le
    _ = t := by simp

end CST2.AuditBook
#print axioms CST2.AuditBook.extras_le
#print axioms CST2.AuditBook.earlier
#print axioms CST2.AuditBook.paid
#print axioms CST2.AuditBook.budget
