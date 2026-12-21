import ProductAverage
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! Appendix A.2. Count tuples of old leaf queries with replacement.
The set of agreeing, present leaves is fixed before the tuple is drawn. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.OldSample
open ProductAverage

variable {n : ℕ}

/-- Every tuple in G is counted, including those with repeated positions. -/
theorem exact_hits (s : ℕ) (G : Finset (Fin n)) :
    prob (fun x : Fin s → Fin n => ∀ i, x i ∈ G) = ((G.card : ℚ) / n)^s := by
  let f := fun x : Fin s → G => fun i => (x i).val
  have hi : Function.Injective f := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun h i)
  have he : @filter _ (fun x : Fin s → Fin n => ∀ i, x i ∈ G)
      (fun _ => Classical.propDecidable _) univ = univ.image f := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h
      exact mem_image.mpr ⟨fun i => ⟨x i,h i⟩,mem_univ _,rfl⟩
    · intro h
      obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact fun i => (y i).property
  unfold prob
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,div_pow]

theorem bound (T s : ℕ) (G : Finset (Fin n)) (hn : 0 < n) :
    prob (fun x : Fin s → Fin n => G.card < T ∧ ∀ i, x i ∈ G) ≤
      (((T-1:ℕ):ℚ)/n)^s := by
  have hpos : (0:ℚ) < n := Nat.cast_pos.mpr hn
  by_cases h : G.card < T
  · simp only [h,true_and]
    rw [exact_hits]
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hpos.le)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hpos.le) _
  · simp only [prob,h,false_and,filter_false,card_empty,Nat.cast_zero,zero_div]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le) _

/-- Extra randomness may be exposed after sampling without changing the charge. -/
theorem with_tape (Y : Type) [Fintype Y] [Nonempty Y]
    (T s : ℕ) (G : Finset (Fin n)) (hn : 0 < n) :
    prob (fun x : (Fin s → Fin n) × Y => G.card < T ∧ ∀ i, x.1 i ∈ G) ≤
      (((T-1:ℕ):ℚ)/n)^s := by
  let _ : Nonempty (Fin s → Fin n) := ⟨fun _ => ⟨0,hn⟩⟩
  exact pointwise (Equiv.prodComm _ _) _ _ (fun _ => bound T s G hn)

end CST2.OldSample
#print axioms CST2.OldSample.exact_hits
#print axioms CST2.OldSample.bound
#print axioms CST2.OldSample.with_tape
