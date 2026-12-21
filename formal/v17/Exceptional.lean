import TwoRanks

/-! Appendix A.3. The exceptional point population P may have many
different messages at a single challenge. We invoke A.1 only on
subpopulations that have at most one message per challenge. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.Exceptional
open RankFilter RowSpan Retain Growth
set_option maxHeartbeats 1000000

variable {E P V I U : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U] [Fintype I] [Fintype P]
  {r : P → E} {y : P → V} {D : I → V →ₗ[E] U}
  {F₀ F₁ : I → U} {present : Finset I} {Z T L : ℕ}

/-- The hypotheses about the frozen two halves. Every challenge
fiber inherits the simultaneous list bound. -/
structure Data (r : P → E) (y : P → V) (D : I → V →ₗ[E] U)
    (F₀ F₁ : I → U) (present : Finset I) (Z T L : ℕ) : Prop where
  hZT : Z < T
  hT : T ≤ Fintype.card I
  near : Near r y D F₀ F₁ present T
  noLift : ∀ x, Affine.NoLift r y D F₀ F₁ present x
  dist : Dist D Z
  list : ∀ a, (univ.filter fun x => r x = a).card ≤ L

theorem Data.fibers (h : Data r y D F₀ F₁ present Z T L) (s : Finset P) :
    s.card ≤ L * (s.image r).card := by
  apply card_le_mul_card_image
  intro a _
  refine (card_le_card ?_).trans (h.list a)
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

theorem Data.card_bound [Fintype E] (h : Data r y D F₀ F₁ present Z T L) :
    Fintype.card P ≤ Fintype.card E * L := by
  rw [Nat.mul_comm, ← card_univ (α := P)]
  exact (h.fibers univ).trans (Nat.mul_le_mul_left _ (card_le_univ _))

variable [FiniteDimensional E V]

/-- A.1 applied to any family of representatives. This lemma also covers
the cases of an empty family or a single challenge. -/
theorem Data.restrict (h : Data r y D F₀ F₁ present Z T L) {X : Type} [Fintype X]
    (f : X → P) (hr : Function.Injective (r ∘ f)) :
    let d := finrank E (Submodule.span E (Set.range (point r y ∘ f)))
    let j := finrank E (Submodule.span E (Set.range (doubled r (point r y) ∘ f)))
    let n := Fintype.card I
    let c := rate n Z T
    (Fintype.card X : ℚ) ≤ n * c ^ (d - 2) ∧
    (Fintype.card X : ℚ) ≤ max ((n : ℚ) + d) (c*d) * c ^ (j - d - 1) := by
  exact TwoRanks.sharpened (r := r ∘ f) (y := y ∘ f) hr h.hZT h.hT
    (fun x => h.near (f x)) (fun x => h.noLift (f x)) h.dist

theorem Data.selected (h : Data r y D F₀ F₁ present Z T L)
    {t : Finset P} (hr : Set.InjOn r ↑t) (ht : 2 ≤ t.card) :
    let d := finrank E (Submodule.span E (point r y '' (t : Set P)))
    let j := finrank E (Submodule.span E (doubled r (point r y) '' (t : Set P)))
    let n := Fintype.card I
    let c := rate n Z T
    2 ≤ d ∧ d ≤ j ∧ (t.card : ℚ) ≤ max ((n : ℚ) + d) (c*d) * c ^ (j-d-1) := by
  let f : t → P := fun x => x
  have hr' : Function.Injective (r ∘ f) :=
    fun x y he => Subtype.ext (hr x.property y.property he)
  have hdim := dim_two hr' (y ∘ f) (by rw [Fintype.card_coe]; exact ht)
  have hle := Submodule.finrank_mono (le_aug (r ∘ f) (space (r ∘ f) (y ∘ f)))
  rw [space, dim_rows] at hdim
  rw [space, aug_rows, dim_rows, dim_rows] at hle
  have hs := (h.restrict f hr').2
  rw [Fintype.card_coe] at hs
  rw [Set.image_eq_range, Set.image_eq_range]
  exact ⟨hdim, hle, hs⟩

/-- Count every P-index lying in an ordinary span, including all
different messages at each surviving challenge. -/
theorem Data.hull_bound (h : Data r y D F₀ F₁ present Z T L)
    {j : ℕ} (w : Fin j → P) :
    let W := Submodule.span E (Set.range (point r y ∘ w))
    ((univ.filter fun x => point r y x ∈ W).card : ℚ) ≤
      (L : ℚ) * Fintype.card I * rate (Fintype.card I) Z T ^ (finrank E W - 2) := by
  intro W
  let H := univ.filter fun x => point r y x ∈ W
  let A := H.image r
  have repr : ∀ a : A, ∃ x ∈ H, r x = (a : E) :=
    fun a => mem_image.mp a.property
  choose f hf hfr using repr
  have hi : Function.Injective (r ∘ f) := by
    intro a b he
    exact Subtype.ext ((hfr a).symm.trans (he.trans (hfr b)))
  have hle : Submodule.span E (Set.range (point r y ∘ f)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (mem_filter.mp (hf a)).2
  have hs := (h.restrict f hi).1
  rw [Fintype.card_coe] at hs
  have hpow := pow_le_pow_right₀ (rate_one_le h.hZT h.hT)
    (Nat.sub_le_sub_right (Submodule.finrank_mono hle) 2)
  calc
    (H.card : ℚ) ≤ (L : ℚ) * A.card := by exact_mod_cast h.fibers H
    _ ≤ L * ((Fintype.card I : ℚ) * rate (Fintype.card I) Z T ^ (finrank E W - 2)) :=
      mul_le_mul_of_nonneg_left
        (hs.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := (mul_assoc ..).symm

end CST2.Exceptional
#print axioms CST2.Exceptional.Data.fibers
#print axioms CST2.Exceptional.Data.card_bound
#print axioms CST2.Exceptional.Data.restrict
#print axioms CST2.Exceptional.Data.selected
#print axioms CST2.Exceptional.Data.hull_bound
