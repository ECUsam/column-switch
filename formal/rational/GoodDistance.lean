import Good

/-! A puncture lemma for any code of dimension b meeting the Singleton bound.
It works over an arbitrary field, including a scalar extension. -/
noncomputable section
open Finset
namespace RationalSwitch.Good
open scoped Classical
variable {F : Type} [Field F] {n b r : ℕ}

abbrev Encoder (F : Type) [Field F] (n k : ℕ) := (Fin k → F) →ₗ[F] (Fin n → F)

/-- Any b positions determine the information vector. -/
def Distance (code : Encoder F n b) : Prop :=
  ∀ S : Finset (Fin n), b ≤ S.card → ∀ g, (∀ i ∈ S, code g i = 0) → g = 0

/-- The r shifts of a single witness are independent modulo the code. -/
def Independent (code : Encoder F n b) (shifts : Encoder F n r) (S : Finset (Fin n)) : Prop :=
  ∀ f g, (∀ i ∈ S, shifts f i = code g i) → f = 0

private theorem lost_independent {code : Encoder F n b} {shifts : Encoder F n r}
    (hd : Distance code) {S T : Finset (Fin n)} (hs : b + r < S.card)
    (hT : T ⊆ S) (ht : T.card = r + 1) (f : ↥T → Fin r → F) (g : ↥T → Fin b → F)
    (heq : ∀ x : ↥T, ∀ i ∈ S.erase x.val, shifts (f x) i = code (g x) i)
    (hne : ∀ x : ↥T, shifts (f x) x.val ≠ code (g x) x.val) :
    LinearIndependent F f := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hsum
  have hleft : ∀ i, (∑ x, c x * shifts (f x) i) = 0 := by
    intro i
    simpa [map_sum, sum_apply] using congrFun (congrArg shifts hsum) i
  have hg : ∑ x, c x • g x = 0 := by
    apply hd (S \ T) (by rw [card_sdiff_of_subset hT]; omega)
    intro i hi
    obtain ⟨hiS, hiT⟩ := mem_sdiff.mp hi
    rw [← hleft i]
    have hh : (∑ x, c x * code (g x) i) = ∑ x, c x * shifts (f x) i := by
      apply sum_congr rfl
      intro x _
      have hix : i ≠ x.val := fun e => hiT (e.symm ▸ x.property)
      rw [heq x i (mem_erase.mpr ⟨hix, hiS⟩)]
    simpa [map_sum, sum_apply] using hh
  intro x
  have hright : (∑ y, c y * code (g y) x.val) = 0 := by
    simpa [map_sum, sum_apply] using congrFun (congrArg code hg) x.val
  have z : (∑ y, c y * (shifts (f y) x.val - code (g y) x.val)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hleft, hright, sub_zero]
  rw [sum_eq_single_of_mem x (mem_univ _) ?_] at z
  · exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (hne x))
  intro y _ hy
  have e : x.val ≠ y.val := fun h => hy (Subtype.ext h.symm)
  rw [heq y _ (mem_erase.mpr ⟨e, hT x.property⟩), sub_self, mul_zero]

/-- Among any r+1 candidate losses some deletion preserves independence.
The disjoint one-point errors would otherwise be independent modulo the code. -/
theorem punctures_of_distance {code : Encoder F n b} (hd : Distance code)
    (shifts : Encoder F n r) : Punctures b r (Independent code shifts) := by
  intro S hS hs
  let lost := S.filter fun x => ¬ Independent code shifts (S.erase x)
  have bound : lost.card ≤ r := by
    by_contra! h
    obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (show r + 1 ≤ lost.card from h)
    have hsub : T ⊆ S := hT.trans (filter_subset _ _)
    have witnesses : ∀ x : ↥T, ∃ f g, (∀ i ∈ S.erase x.val, shifts f i = code g i) ∧
        shifts f x.val ≠ code g x.val := by
      intro x
      have hx := (mem_filter.mp (hT x.property)).2
      unfold Independent at hx
      push Not at hx
      obtain ⟨f, g, hfg, hf⟩ := hx
      refine ⟨f, g, hfg, fun e => hf (hS f g ?_)⟩
      intro i hi
      by_cases he : i = x.val
      · exact he.symm ▸ e
      exact hfg i (mem_erase.mpr ⟨he, hi⟩)
    choose f g hg he using witnesses
    have hle := (lost_independent hd hs hsub ht f g hg he).fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hle
    omega
  have hp := card_filter_add_card_filter_not (s := S) (fun x => Independent code shifts (S.erase x))
  unfold lost at bound
  omega

/-- The same witness works for all deletions counted in the lower bound. -/
theorem witness_punctures {code : Encoder F n b} (hd : Distance code)
    {Λ : Type} (shifts : Λ → Encoder F n r) :
    Punctures b r (fun S => ∃ a, Independent code (shifts a) S) := by
  rintro S ⟨a, ha⟩ hs
  apply (punctures_of_distance hd _ S ha hs).trans
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, a, (mem_filter.mp hi).2⟩

end RationalSwitch.Good
