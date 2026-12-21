import V16TailRow

/-! A fixed nonzero message vanishes in one random row only when all
selected entries vanish, or a nontrivial linear form in the independent
coefficients vanishes. Repeated indices are allowed in both cases. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Tail
open ProductAverage
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

theorem cover {B : Type} [Fintype B] (A P Q : B → Prop)
    (h : ∀ w, A w → P w ∨ Q w) : prob A ≤ prob P + prob Q := by
  have sub : univ.filter A ⊆ univ.filter P ∪ univ.filter Q := by
    intro w hw
    have hw' := h w (mem_filter.mp hw).2
    simpa only [mem_union,mem_filter,mem_univ,true_and] using hw'
  unfold prob
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))) (Nat.cast_nonneg _)

variable {F : Type} [Field F] [Fintype F] {k n : ℕ} [NeZero n]

theorem tap (a : Fin n → F) (ha : Function.Injective a) (x : Fin k → F) (hx : x ≠ 0)
    (d : ℕ) :
    prob (fun r : Row F n d => mixed a x r = 0) ≤
      1/(Fintype.card F:ℚ) + (((k-1:ℕ):ℚ)/n)^d := by
  let v := fun t : Fin d → Fin n => fun i => MotherRoot.row (a (t i)) x
  let G := univ.filter fun i => MotherRoot.row (a i) x = 0
  let P := fun r : Row F n d => v r.1 ≠ 0 ∧ mixed a x r = 0
  let Q := fun r : Row F n d => ∀ i, r.1 i ∈ G
  refine (cover _ P Q ?_).trans (add_le_add ?_ ?_)
  · intro r hr
    by_cases hv : v r.1 = 0
    · exact Or.inr fun i => mem_filter.mpr ⟨mem_univ _,congrFun hv i⟩
    · exact Or.inl ⟨hv,hr⟩
  · refine pointwise (Equiv.refl (Row F n d)) P _ ?_
    intro t
    change prob (fun y : Fin d → F => v t ≠ 0 ∧ (∑ i, v t i * y i) = 0) ≤ _
    by_cases ht : v t = 0
    · simp only [prob,ht,ne_eq,not_true_eq_false,false_and,filter_false,card_empty,
        Nat.cast_zero,zero_div]
      exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · have h := Batch28.independent (0:F) (v t) ht
      have hdec : (fun a b : Fin d => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (Fin d)) := Subsingleton.elim _ _
      rw [hdec] at h
      simpa only [ne_eq,ht,not_false_eq_true,true_and,zero_add] using h
  · refine pointwise (Equiv.prodComm _ _) Q _ ?_
    intro _
    change prob (fun t : Fin d → Fin n => ∀ i, t i ∈ G) ≤ _
    rw [OldSample.exact_hits]
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (MotherRoot.zeros a ha x hx))
        (Nat.cast_nonneg _)) d

end CST2.V16Tail
