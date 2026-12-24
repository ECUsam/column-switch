import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic

/-! The seed part of Theorem 4.4. Counts are finite and denominators are
cleared. The arbitrary tail and target in each slice may depend on the
other seeds, but not on the first seed. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.Seed

variable {E Ω : Type} [Field E] [Fintype E] [Fintype Ω] {M : ℕ}

/-- Each coordinate of the transformed difference has its own monomial. -/
theorem single (v tail : Fin M → E) (a : E) (hv : v ≠ 0) :
    (univ.filter fun z : E => ∑ i : Fin M, v i * (z ^ (i.val+2) + tail i) = a).card ≤ M+1 := by
  let p : E[X] := (∑ i : Fin M, C (v i) * X ^ (i.val+2)) -
      C (a - ∑ i : Fin M, v i * tail i)
  have hc (i : Fin M) : p.coeff (i.val+2) = v i := by
    simp only [p, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C]
    simp [Fin.ext_iff.symm]
  have hp : p ≠ 0 := by
    intro h
    apply hv
    funext i
    rw [← hc, h, coeff_zero]
    rfl
  have hd : p.natDegree ≤ M+1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · rw [natDegree_C]
      exact Nat.zero_le _
  refine le_trans (card_le_card ?_)
    ((Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hd))
  intro z hz
  have he := (mem_filter.mp hz).2
  simp only [mul_add, sum_add_distrib] at he
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  simp only [p, eval_sub, eval_finsetSum, eval_C, eval_mul, eval_pow, eval_X]
  exact sub_eq_zero.mpr (eq_sub_of_add_eq he)

/-- Condition on an arbitrary finite tape independent of the first seed. -/
theorem sliced (v : Fin M → E) (tail : Ω → Fin M → E) (a : Ω → E) (hv : v ≠ 0) :
    (univ.filter fun z : E × Ω =>
      ∑ i : Fin M, v i * (z.1 ^ (i.val+2) + tail z.2 i) = a z.2).card ≤
    Fintype.card Ω * (M+1) := by
  let B := fun w : Ω => (univ.filter fun z : E =>
    ∑ i : Fin M, v i * (z ^ (i.val+2) + tail w i) = a w)
  let A := fun w : Ω => (B w).image (fun z => (z,w))
  calc
    _ ≤ (univ.biUnion A).card := by
      apply card_le_card
      rintro ⟨z,w⟩ h
      exact mem_biUnion.mpr ⟨w,mem_univ _,mem_image.mpr ⟨z,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩⟩
    _ ≤ ∑ w : Ω, (A w).card := card_biUnion_le
    _ ≤ ∑ _w : Ω, (M+1) := by
      apply sum_le_sum
      intro w _
      exact card_image_le.trans (single v (tail w) (a w) hv)
    _ = _ := by simp

/-- An unordered-pair union bound for a list fixed before the seed is drawn.
The scaling allows per-pair bounds that already have a denominator cleared. -/
theorem list_scaled {X Ω Y : Type} [Fintype Ω] (key : Ω → X → Y)
    (S : Finset X) (q b : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → q * (univ.filter fun z => key z x = key z y).card ≤ b) :
    q * (univ.filter fun z => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ key z x = key z y).card ≤
    S.card.choose 2 * b := by
  induction S using Finset.induction with
  | empty => simp
  | @insert x S hx ih =>
    let A := fun y => univ.filter fun z => key z x = key z y
    let B := univ.filter fun z => ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ key z u = key z v
    have hA : q * (S.biUnion A).card ≤ S.card * b := by
      apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _y ∈ S, b := by
          apply sum_le_sum
          intro y hy
          exact h x (mem_insert_self ..) y (mem_insert_of_mem hy) (fun e => hx (e.symm ▸ hy))
        _ = _ := by simp
    have hB : q * B.card ≤ S.card.choose 2 * b := by
      apply ih
      intro y hy w hw
      exact h y (mem_insert_of_mem hy) w (mem_insert_of_mem hw)
    rw [card_insert_of_notMem hx, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_mul]
    refine le_trans (Nat.mul_le_mul_left _ (le_trans (card_le_card ?_) (card_union_le (S.biUnion A) B))) ?_
    · intro z hz
      obtain ⟨hu,u,hu₀,v,hv₀,hd,he⟩ := mem_filter.mp hz
      rcases mem_insert.mp hu₀ with rfl|hu' <;> rcases mem_insert.mp hv₀ with rfl|hv
      · exact (hd rfl).elim
      · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨v,hv, mem_filter.mpr ⟨hu,he⟩⟩))
      · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨u,hu',mem_filter.mpr ⟨hu,he.symm⟩⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hu,u,hu',v,hv,hd,he⟩))
    · rw [Nat.mul_add]
      exact Nat.add_le_add hA hB

/-- Number of seeds on which any two distinct members of S collide. -/
theorem list_bound {X Ω Y : Type} [Fintype Ω] (key : Ω → X → Y)
    (S : Finset X) (b : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (univ.filter fun z => key z x = key z y).card ≤ b) :
    (univ.filter fun z => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ key z x = key z y).card ≤
    S.card.choose 2 * b := by
  simpa only [one_mul] using list_scaled key S 1 b (by simpa only [one_mul] using h)

end CST2.Seed

#print axioms CST2.Seed.single
#print axioms CST2.Seed.sliced
#print axioms CST2.Seed.list_scaled
#print axioms CST2.Seed.list_bound
