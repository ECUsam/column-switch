import GoodCount
import GoodPower
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-!
The power-multiplier exception is universal over the first reply. Geometry
collects deterministic facts about the fixed word, before any coins are drawn.
All counting and normalization below take place in Lean.
-/
noncomputable section
open Finset
namespace RationalSwitch.Good
open scoped Classical

variable {F : Type} [Field F] {n b r A w : ℕ} {Reply : Type}

/-- A support may be any matching subset. Include the claimed subset in the
reply type to quantify over every subset as well as every first polynomial. -/
def Exceptional (A : ℕ) (support : Draw F r → Reply → Finset (Fin n))
    (common : Finset (Fin n) → Prop) (ω : Draw F r) : Prop :=
  ∃ g, A ≤ (support ω g).card ∧ ¬ common (support ω g)

/-- Deterministic input. The first implication is the common-denominator
theorem for good supports. Punctures uses the code distance. The small-set
certificate expresses dual annihilation and a nonsingular combination.
Neither the number of exceptional draws nor a probability is a premise. -/
def Geometry (b r A w : ℕ) (support : Draw F r → Reply → Finset (Fin n))
    (common : Finset (Fin n) → Prop) : Prop :=
  b + r ≤ A ∧ 0 < w ∧ ∃ bad : Finset (Fin n) → Prop,
    (∀ S, A ≤ S.card → ¬ common S → bad S) ∧
    Punctures b r bad ∧
    ∀ R, R.card = b + r → bad R → ∃ W : Checks F r,
      (∀ i j, (W i j).natDegree ≤ w - 1) ∧ Separates W ∧
      ∀ ω g, R ⊆ support ω g → (specialize W ω.1).mulVec ω.2 = 0

/-- The common incidence argument also applies to other draw distributions,
by taking the draw space to be the uniform space of their random seeds. -/
theorem allRepliesCount {Ω : Type} {M : ℕ}
    {support : Ω → Reply → Finset (Fin n)} {bad : Finset (Fin n) → Prop}
    (hA : b + r ≤ A) (hdel : Punctures b r bad)
    (E : Finset Ω) (hE : ∀ ω ∈ E, ∃ g, A ≤ (support ω g).card ∧ bad (support ω g))
    (hsmall : ∀ R, R.card = b + r → bad R →
      #{ω ∈ E | ∃ g, R ⊆ support ω g} ≤ M) :
    E.card * Nat.choose (A - r) b ≤ Nat.choose n (b + r) * M := by
  let Y := (powersetCard (b + r) (univ : Finset (Fin n))).filter bad
  have hY : Y.card ≤ Nat.choose n (b + r) := by
    apply (card_le_card (filter_subset _ _)).trans
    simp
  apply le_trans _ (Nat.mul_le_mul_right M hY)
  apply incidence E Y (fun ω R => ∃ g, R ⊆ support ω g)
  · intro ω hω
    obtain ⟨g, hsize, hbad⟩ := hE ω hω
    let j := (support ω g).card - (b + r)
    have hs : (support ω g).card = b + r + j := by unfold j; omega
    apply (Nat.choose_le_choose b (show A - r ≤ b + j by omega)).trans
    apply (manySubsets hdel j _ hbad hs).trans
    apply card_le_card
    intro R hR
    obtain ⟨hR, hb⟩ := mem_filter.mp hR
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hR
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, hb⟩, g, hsub⟩
  · intro R hR
    obtain ⟨hR, hb⟩ := mem_filter.mp hR
    exact hsmall R (mem_powersetCard.mp hR).2 hb

variable [Fintype F] {support : Draw F r → Reply → Finset (Fin n)}
  {common : Finset (Fin n) → Prop}

theorem powerRepliesCount (H : Geometry b r A w support common) (E : Finset (Draw F r))
    (hE : ∀ ω ∈ E, Exceptional A support common ω) :
    E.card * Nat.choose (A - r) b ≤ Nat.choose n (b + r) * (Fintype.card F ^ r * w ^ r) := by
  obtain ⟨hA, hw, bad, hbad, hdel, hdual⟩ := H
  apply allRepliesCount (support := support) hA hdel E
  · intro ω hω
    obtain ⟨g, hs, hnot⟩ := hE ω hω
    exact ⟨g, hs, hbad _ hs hnot⟩
  intro R hR hb
  obtain ⟨W, hd, hsep, hpass⟩ := hdual R hR hb
  have h := powerCount W hd hsep
  rw [Nat.sub_add_cancel hw] at h
  apply le_trans _ h
  apply card_le_card
  intro ω hω
  obtain ⟨g, hg⟩ := (mem_filter.mp hω).2
  exact mem_filter.mpr ⟨mem_univ _, hpass ω g hg⟩

/-- All adaptive first replies, with the exact binomial and width factors. -/
theorem allFirstReplies (H : Geometry b r A w support common) (E : Finset (Draw F r))
    (hE : ∀ ω ∈ E, Exceptional A support common ω) :
    (E.card : ℚ) ≤ (Nat.choose n (b + r) : ℚ) / Nat.choose (A - r) b *
      ((w : ℚ) / Fintype.card F) ^ r * Fintype.card (Draw F r) := by
  have hb : 0 < (Nat.choose (A - r) b : ℚ) := by
    have hA := H.1
    exact_mod_cast Nat.choose_pos (show b ≤ A - r by omega)
  have hp : 0 < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos
  have h : (E.card : ℚ) * Nat.choose (A - r) b ≤
      Nat.choose n (b + r) * ((Fintype.card F : ℚ)^r * (w : ℚ)^r) := by
    exact_mod_cast powerRepliesCount H E hE
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      div_pow, div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hb (pow_pos hp r))]
  calc
    _ = (E.card : ℚ) * Nat.choose (A - r) b * (Fintype.card F : ℚ)^r := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (pow_pos hp r).le).trans_eq (by ring)

/-- Sum form for use with a single fresh coordinate of a larger random tape. -/
theorem allFirstRepliesSum (H : Geometry b r A w support common) (E : Draw F r → Prop)
    [DecidablePred E] (hE : ∀ ω, E ω → Exceptional A support common ω) :
    (∑ x, if E x then (1 : ℚ) else 0) ≤ (Fintype.card (Draw F r) : ℚ) *
      ((Nat.choose n (b + r) : ℚ) / Nat.choose (A - r) b *
        ((w : ℚ) / Fintype.card F)^r) := by
  rw [sum_boole, mul_comm]
  exact allFirstReplies H (univ.filter E) (fun ω h => hE ω (mem_filter.mp h).2)

end RationalSwitch.Good
