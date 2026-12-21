import V17PathDefs

/-! Finite sample spaces allow a common precision to be used for all
samples that fail the desired conclusion. No monotonicity in the
precision and no assumption on the choice of witnesses is required. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Trim
open ProductAverage
variable {Ω : Type} (good : ℝ → Ω → Prop) (done : Ω → Prop)

theorem threshold (s : Finset Ω)
    (step : ∀ w, (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ good ε w) → done w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ w ∈ s, good ε w → done w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha,h⟩ := ih
    by_cases ok : done x
    · refine ⟨a,ha,?_⟩
      intro e he he' w hw hg
      rcases mem_insert.mp hw with rfl|hold
      · exact ok
      · exact h e he he' w hold hg
    · have no := mt (step x) ok
      push Not at no
      obtain ⟨b,hb,fail⟩ := no
      refine ⟨min a b,lt_min ha hb,?_⟩
      intro e he he' w hw hg
      rcases mem_insert.mp hw with rfl|hold
      · exact (fail e he (he'.trans (min_le_right ..)) hg).elim
      · exact h e he (he'.trans (min_le_left ..)) w hold hg

theorem mono [Fintype Ω] (A B : Ω → Prop) (sub : ∀ w, A w → B w) :
    prob A ≤ prob B := by
  unfold prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  exact fun w hw => mem_filter.mpr ⟨mem_univ _,sub w (mem_filter.mp hw).2⟩

theorem limit [Fintype Ω] (q : ℚ)
    (h : ∀ ε, 0 < ε → prob (fun w => ¬ good ε w) ≤ q)
    (step : ∀ w, (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ good ε w) → done w) :
    prob (fun w => ¬ done w) ≤ q := by
  obtain ⟨a,ha,hh⟩ := threshold good done univ step
  refine le_trans ?_ (h a ha)
  let A := fun w => ¬ done w
  let B := fun w => ¬ good a w
  have sub : ∀ w, A w → B w := fun w no yes => no (hh a ha le_rfl w (mem_univ _) yes)
  exact mono A B sub

end CST2.V17Trim
