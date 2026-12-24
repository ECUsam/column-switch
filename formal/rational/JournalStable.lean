import JournalBase

/-! Resampling identities for the adaptive gate and prediction tests.
Even a predicted coordinate never actually read has a fixed prehistory. -/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Journal
open Compose

variable {I H R : Type} {A : I → Type} [DecidableEq I]
    (s : Layout A) (p : Joint.Program A H R) (w : Tape A) (i : I) (a : A i)

theorem word_before {j : I} (hj : j ∈ earlier (calls p w) i) :
    s.word (Function.update w i a) j = s.word w j := by
  simp [Layout.word, before_ne hj]

theorem targets_before (j : I) (hj : j = i ∨ j ∈ earlier (calls p w) i) :
    targets s (Function.update w i a) (calls p (Function.update w i a)) j =
      targets s w (calls p w) j := by
  have he := (adaptive p w i a).1
  have eq : earlier (calls p (Function.update w i a)) j = earlier (calls p w) j := by
    rcases hj with rfl | h
    · exact he
    · have ht : j ∈ earlier (calls p (Function.update w i a)) i := he.symm ▸ h
      rw [← nested ht, he, nested h]
  unfold targets
  rw [eq]
  apply Finset.image_congr
  intro g hg
  have belongs := List.mem_toFinset.mp (mem_filter.mp hg).1
  have ne : g ≠ i := by
    rcases hj with rfl | h
    · exact before_ne belongs
    · exact before_ne ((first_iff _ _ _).mpr
        (((first_iff _ _ _).mp belongs).trans ((first_iff _ _ _).mp h)))
  simp [target, Layout.word, ne]

theorem gate_before (hw : (s.code i).isWork) :
    gate s (Function.update w i a) (calls p (Function.update w i a)) i =
      gate s w (calls p w) i := by
  have fixed : target s (Function.update w i a) i = target s w i := by
    unfold target
    cases e : s.code i <;> simp [e, Code.isWork] at hw ⊢
  unfold gate
  rw [(adaptive p w i a).1, fixed]
  apply decide_eq_decide.mpr
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  unfold collision
  rw [word_before s p w i a hg, targets_before s p w i a g (.inr hg)]

theorem assigned_unknown {l : List I} {v : Tape A} (j : I)
    (ha : assigned (book s v l) i j) :
    j ∈ l ∧ i ∉ earlier l j ∧ route s l j = i := by
  obtain ⟨mem, ticketEq⟩ := ha
  obtain ⟨seen, g, c, u, d, tag, unknown⟩ := mem_filter.mp mem
  change ticket s v l j = i at ticketEq
  have eq : ticket s v l j = route s l j := by
    rcases unknown with hg | hw <;> simp [ticket, *]
  rw [eq] at ticketEq
  refine ⟨List.mem_toFinset.mp seen, ?_, ticketEq⟩
  rw [← ticketEq]
  by_cases hg : g ∈ earlier l j
  · simpa only [route, tag, not_true_eq_false, hg, ite_false] using unknown.resolve_left
      (not_not.mpr hg)
  · simp [route, tag, hg]

theorem same_prefix {j : I} (mem : j ∈ calls p w) (unseen : i ∉ earlier (calls p w) j) :
    j ∈ calls p (Function.update w i a) ∧
    earlier (calls p (Function.update w i a)) j = earlier (calls p w) j := by
  obtain ⟨he, hm⟩ := adaptive p w i a
  by_cases eq : i = j
  · subst j
    exact ⟨hm.mpr mem, he⟩
  have h := order mem eq unseen
  have hh : j ∈ earlier (calls p (Function.update w i a)) i := by rw [he]; exact h
  exact ⟨first_seen hh, by rw [← nested hh, he, nested h]⟩

theorem resample_assigned (j : I)
    (ha : assigned (log s p w) i j) :
    assigned (log s p (Function.update w i a)) i j ∧
    guessWord s (calls p (Function.update w i a)) j = guessWord s (calls p w) j := by
  obtain ⟨mem, unseen, routeEq⟩ := assigned_unknown s i j ha
  obtain ⟨heard, he⟩ := same_prefix p w i a mem unseen
  obtain ⟨_, g, c, u, d, tag, unknown⟩ := mem_filter.mp ha.1
  refine ⟨⟨mem_filter.mpr ⟨List.mem_toFinset.mpr heard, g, c, u, d, tag,
    by rw [he]; exact unknown⟩, ?_⟩, by simp [guessWord, tag, he]⟩
  change ticket s _ _ j = i
  refine Eq.trans ?_ routeEq
  rcases unknown with h | h <;> simp [ticket, route, tag, he, h]

theorem stable_assigned (j : I) :
    assigned (log s p (Function.update w i a)) i j ↔ assigned (log s p w) i j := by
  constructor
  · intro ha
    have h := (resample_assigned s p _ i (w i) j ha).1
    simpa using h
  · exact fun h => (resample_assigned s p w i a j h).1

end RationalSwitch.Journal
