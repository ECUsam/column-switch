import HybridRaw

/-!
Work links in the shared compression log. Reserve at most one state per
previous non-final-work query for the work recognizer. If a pad query
has already been recognized, its state is already reserved by the earlier
work link. In particular the work-final queries themselves add no targets.

These targets enforce the work portion of the no-hit condition. Distinct
IV and tree starts and the other kinds of links are separate obligations.
-/

open scoped Classical
noncomputable section
namespace CST2.HybridRaw

variable {S B : Type} (f : Layout S B) (C : S × B → S)

def reserve (x : S × B) : S := if First f x then C x else x.1

def targets (log : List (S × B)) : Finset S :=
  (others f C log).image (reserve f C)

theorem targets_le (log : List (S × B)) :
    (targets f C log).card ≤ M f C log := Finset.card_image_le

theorem first_reserved {log : List (S × B)} {x : S × B}
    (hx : x ∈ log) (h : First f x) : C x ∈ targets f C log := by
  exact Finset.mem_image.mpr ⟨x, (mem_others f C).mpr ⟨hx, first_not_final f C h⟩,
    by simp only [reserve, ite_eq_left h]⟩

theorem pad_reserved {log : List (S × B)} {y : S × B}
    (hy : y ∈ log) (h : y.2 = f.pad) : y.1 ∈ targets f C log := by
  by_cases hdone : y ∈ finals f C log
  · obtain ⟨_, x, hx, hf, _, he⟩ := (mem_finals f C).mp hdone
    rw [← he]
    exact first_reserved f C hx hf
  · have hn : ¬ First f y := by
      intro hf
      exact f.separate (h ▸ hf.2)
    exact Finset.mem_image.mpr ⟨y, (mem_others f C).mpr ⟨hy, hdone⟩,
      by simp only [reserve, ite_eq_right hn]⟩

/-- This test is on the fresh answer and the strictly earlier log only.
It makes no assumption about future answers. -/
def Clear (log : List (S × B)) : Prop :=
  ∀ x ∈ log, First f x → C x ∉ targets f C (log.take (log.idxOf x))

variable {log : List (S × B)} {x y : S × B}

theorem link_injective (ok : Clear f C log)
    (hx : x ∈ log) (xf : First f x) (hy : y ∈ log) (yf : First f y)
    (he : C x = C y) : x = y := by
  rcases lt_trichotomy (log.idxOf x) (log.idxOf y) with lt | eq | gt
  · apply False.elim
    apply ok y hy yf
    rw [← he]
    exact first_reserved f C ((List.mem_take_iff_idxOf_lt hx).mpr lt) xf
  · exact (List.idxOf_inj hx).mp eq
  · apply False.elim
    apply ok x hx xf
    rw [he]
    exact first_reserved f C ((List.mem_take_iff_idxOf_lt hy).mpr gt) yf

/-- A padding query presented before a corresponding first block
would have put this state in the target set of that first block. -/
theorem work_order (ok : Clear f C log) (hx : x ∈ log) (xf : First f x)
    (hy : finish f C x ∈ log) :
    log.idxOf x < log.idxOf (finish f C x) := by
  rcases lt_trichotomy (log.idxOf x) (log.idxOf (finish f C x)) with lt | eq | gt
  · exact lt
  · have he := (List.idxOf_inj hx).mp eq
    have h := xf.2
    rw [he] at h
    exact (f.separate h).elim
  · exact (ok x hx xf (pad_reserved f C ((List.mem_take_iff_idxOf_lt hy).mpr gt) rfl)).elim

theorem unique_first (ok : Clear f C log) (hy : y ∈ finals f C log) :
    ∃! z, z ∈ log ∧ First f z ∧ log.idxOf z < log.idxOf y ∧ finish f C z = y := by
  obtain ⟨_, z, hz, zf, ht, he⟩ := (mem_finals f C).mp hy
  refine ⟨z, ⟨hz, zf, ht, he⟩, ?_⟩
  rintro u ⟨hu, uf, _, heu⟩
  exact link_injective f C ok hu uf hz zf (congrArg Prod.fst (heu.trans he.symm))

/-- Distinct first blocks for which both raw inputs have been queried.
No order condition occurs in this definition. -/
def completed (l : List (S × B)) : Finset (S × B) :=
  l.toFinset.filter (fun z => First f z ∧ finish f C z ∈ l)

theorem logged_iff (ok : Clear f C log) :
    finals f C log = (completed f C log).image (finish f C) := by
  ext z
  rw [mem_finals, Finset.mem_image]
  constructor
  · rintro ⟨hz, u, hu, uf, _, he⟩
    refine ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, uf, ?_⟩, he⟩
    rwa [he]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨h, uf, hf⟩ := Finset.mem_filter.mp hu
    have uin := List.mem_toFinset.mp h
    exact ⟨hf, u, uin, uf, work_order f C ok uin uf hf, rfl⟩

theorem D_eq_completed (ok : Clear f C log) :
    D f C log = (completed f C log).card := by
  rw [D, logged_iff f C ok, Finset.card_image_iff]
  intro z hz u hu he
  obtain ⟨h, zf, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨h', uf, _⟩ := Finset.mem_filter.mp hu
  exact link_injective f C ok (List.mem_toFinset.mp h) zf (List.mem_toFinset.mp h') uf
    (congrArg Prod.fst he)

end CST2.HybridRaw
