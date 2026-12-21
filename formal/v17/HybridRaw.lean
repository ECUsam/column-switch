import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
CST3, Appendix D.3. Inputs to the one compression function are pairs of
a state and a block. The chronological query log can contain repeats.
Only the earliest use of an input can create its role. In particular,
an old unparsed query cannot become a fresh work completion on replay.

The count D ≤ M is deterministic. It holds for every log, including
any prefix ending on a stop. Uniqueness of the earlier work input is
proved separately under a local test on freshly created links.
-/

open scoped Classical
noncomputable section
namespace CST2.HybridRaw

structure Layout (S B : Type) where
  iv : S
  pad : B
  first : B → Prop
  separate : ¬first pad

variable {S B : Type} (f : Layout S B) (C : S × B → S)

def First (x : S × B) : Prop := x.1 = f.iv ∧ f.first x.2

def finish (x : S × B) : S × B := (C x, f.pad)

def Recognized (log : List (S × B)) (y : S × B) : Prop :=
  ∃ x ∈ log, First f x ∧ log.idxOf x < log.idxOf y ∧ finish f C x = y

def finals (log : List (S × B)) : Finset (S × B) :=
  log.toFinset.filter (Recognized f C log)

def others (log : List (S × B)) : Finset (S × B) :=
  log.toFinset \ finals f C log

def D (log : List (S × B)) : ℕ := (finals f C log).card

def M (log : List (S × B)) : ℕ := (others f C log).card

theorem count_raw (log : List (S × B)) :
    M f C log + D f C log = log.toFinset.card :=
  Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

theorem mem_finals {log : List (S × B)} {y : S × B} :
    y ∈ finals f C log ↔ y ∈ log ∧ Recognized f C log y := by
  simp only [finals, Finset.mem_filter, List.mem_toFinset]

theorem mem_others {log : List (S × B)} {y : S × B} :
    y ∈ others f C log ↔ y ∈ log ∧ y ∉ finals f C log := by
  simp only [others, Finset.mem_sdiff, List.mem_toFinset]

theorem first_not_final {log : List (S × B)} {x : S × B} (hx : First f x) :
    x ∉ finals f C log := by
  intro h
  obtain ⟨_, z, _, _, _, hz⟩ := (mem_finals f C).mp h
  rw [← hz] at hx
  exact f.separate hx.2

/-- A legal second block has fixed contents. Hence different second inputs
need different first inputs, even on paths ending at a collision. -/
theorem covered (log : List (S × B)) :
    finals f C log ⊆ (others f C log).image (finish f C) := by
  intro y hy
  obtain ⟨_, x, hx, hf, _, he⟩ := (mem_finals f C).mp hy
  exact Finset.mem_image.mpr
    ⟨x, (mem_others f C).mpr ⟨hx, first_not_final f C hf⟩, he⟩

theorem D_le_M (log : List (S × B)) : D f C log ≤ M f C log :=
  (Finset.card_le_card (covered f C log)).trans Finset.card_image_le

theorem budget (log : List (S × B)) {P U N t : ℕ} (hn : N ≤ P)
    (ht : M f C log + D f C log + P + U ≤ t) :
    2 * D f C log + N + U ≤ t := by
  have h := D_le_M f C log
  omega

/-- Only the prefix before a raw query matters to its recognition.
Later disclosure of its alleged first block has no effect. -/
theorem frozen {log : List (S × B)} (tail : List (S × B)) {y : S × B}
    (hy : y ∈ log) :
    y ∈ finals f C (log ++ tail) ↔ y ∈ finals f C log := by
  rw [mem_finals, mem_finals]
  constructor
  · rintro ⟨_, x, _, hf, ht, he⟩
    rw [List.idxOf_append_of_mem hy] at ht
    have hx : x ∈ log := by
      by_contra h
      rw [List.idxOf_append_of_notMem h] at ht
      have hu : log.idxOf y ≤ log.length := List.idxOf_le_length
      omega
    rw [List.idxOf_append_of_mem hx] at ht
    exact ⟨hy, x, hx, hf, ht, he⟩
  · rintro ⟨_, x, hx, hf, ht, he⟩
    exact ⟨List.mem_append_left _ hy, x, List.mem_append_left _ hx, hf,
      by rwa [List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hy], he⟩

theorem replay {log tail : List (S × B)} (h : ∀ x ∈ tail, x ∈ log) :
    finals f C (log ++ tail) = finals f C log ∧
    others f C (log ++ tail) = others f C log := by
  have hmem : ∀ x, x ∈ log ++ tail ↔ x ∈ log := by
    intro x
    rw [List.mem_append]
    exact ⟨fun h' => h'.elim id (h x), Or.inl⟩
  have hf : finals f C (log ++ tail) = finals f C log := by
    ext y
    by_cases hy : y ∈ log
    · exact frozen f C tail hy
    · simp only [mem_finals, hmem, hy, false_and]
  refine ⟨hf, ?_⟩
  ext y
  rw [mem_others, mem_others, hmem, hf]

end CST2.HybridRaw
