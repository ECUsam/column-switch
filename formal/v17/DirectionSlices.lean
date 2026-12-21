import Eliminate
import ProductAverage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! A.2. Separate the first k seeds from the remaining tape. The latter
contributes only a fixed shift to the affine constraints, while the
first k coordinates retain their original exponents. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DirectionSlices
open Eliminate

variable {E : Type} [Field E] {m k t : ℕ}

def splitTape (E : Type) (k t : ℕ) :
    (Fin (k+t) → E) ≃ (Fin t → E) × (Fin k → E) where
  toFun x := (fun j => x (Fin.natAdd k j), fun i => x (Fin.castAdd t i))
  invFun p := Fin.append p.2 p.1
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv p := Prod.ext (funext (Fin.append_right p.2 p.1)) (funext (Fin.append_left p.2 p.1))

def front (E : Type) [Field E] (k t : ℕ) : (Fin k → E) →ₗ[E] (Fin (k+t) → E) where
  toFun x := Fin.append x 0
  map_add' x y := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' c x := by
    funext i
    cases i using Fin.addCases <;> simp

theorem append_eq (x : Fin k → E) (y : Fin t → E) :
    Fin.append x y = front E k t x + Fin.append (0 : Fin k → E) y := by
  funext i
  change Fin.append x y i = Fin.append x (0 : Fin t → E) i + Fin.append (0 : Fin k → E) y i
  cases i using Fin.addCases <;> simp

def shift (m k : ℕ) (y : Fin t → E) (l : Fin m) :=
  ∑ i : Fin t, y i ^ (l.val + (Fin.natAdd k i).val + 2)

theorem H_append (m : ℕ) (x : Fin k → E) (y : Fin t → E) :
    H m (Fin.append x y) = H m x + shift m k y := by
  funext l
  simp only [H, shift, Pi.add_apply, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Fin.val_castAdd]

theorem restrict_eq (A : (Fin m → E) →ₗ[E] (Fin k → E))
    (B : (Fin (k+t) → E) →ₗ[E] (Fin k → E)) (b : Fin k → E)
    (x : Fin k → E) (y : Fin t → E) :
    A (H m (Fin.append x y)) + B (Fin.append x y) = b ↔
    A (H m x) + B.comp (front E k t) x =
      b - (A (shift m k y) + B (Fin.append (0 : Fin k → E) y)) := by
  rw [H_append, map_add, append_eq, map_add, add_add_add_comm, LinearMap.comp_apply,
    eq_sub_iff_add_eq]

variable [Fintype E]

theorem cost_identity (E : Type) [Field E] [Fintype E] (m k : ℕ) :
    (((∏ i : Fin k, (m+i.val+1 : ℕ)) : ℕ) : ℚ) =
    cost (Fintype.card E) m k * Fintype.card (Fin k → E) := by
  have hQ : (Fintype.card E : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [cost, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero _ hQ),
    Nat.cast_prod, Finset.prod_range]

/-- Average any uniform probability bound on all square slices of one A. -/
theorem average {R : ℕ} (hkR : k ≤ R) (A : (Fin m → E) →ₗ[E] (Fin k → E)) (p : ℚ)
    (core : ∀ (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E),
      ((univ.filter fun z => A (H m z) + B z = b).card : ℚ) ≤ p * Fintype.card (Fin k → E))
    (B : (Fin R → E) →ₗ[E] (Fin k → E)) (b : Fin k → E) :
    ((univ.filter fun z => A (H m z) + B z = b).card : ℚ) ≤ p * Fintype.card (Fin R → E) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hkR
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp
  apply le_trans (b := ProductAverage.prob (fun z => A (H m z) + B z = b))
  · unfold ProductAverage.prob
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    simpa only [mem_filter] using hz
  refine ProductAverage.average (splitTape E k t) (fun z => A (H m z) + B z = b)
    (fun y => univ.filter fun x => A (H m x) + B.comp (front E k t) x =
      b - (A (shift m k y) + B (Fin.append (0 : Fin k → E) y))) _ ?_ ?_
  · intro y x h
    exact mem_filter.mpr ⟨mem_univ _, (restrict_eq A B b x y).mp h⟩
  · exact fun _ => core _ _

/-- A uniform bound on every square system gives the direction lemma
for a tape of arbitrary length, including the case k = R. -/
theorem direction (R : ℕ)
    (core : ∀ k : ℕ, 1 ≤ k → ∀ A : (Fin m → E) →ₗ[E] (Fin k → E),
      Function.Surjective A → ∀ (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E),
      (univ.filter fun z => A (H m z) + B z = b).card ≤ ∏ i : Fin k, (m+i.val+1 : ℕ)) :
    Direction E m R := by
  intro k hk hkR A hA B b
  apply average hkR A _ _ B b
  intro B' b'
  rw [← cost_identity]
  exact Nat.cast_le.mpr (core k hk A hA B' b')

/-- The reversed pivot assignment gives a sharper square bound. It
survives slicing without any loss in the numerator. -/
theorem sharp {R : ℕ}
    (core : ∀ k : ℕ, 1 ≤ k → ∀ A : (Fin m → E) →ₗ[E] (Fin k → E),
      Function.Surjective A → ∀ (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E),
      (univ.filter fun z => A (H m z) + B z = b).card ≤ (m+1)^k)
    (h1 : 1 ≤ k) (hk : k ≤ R) (A : (Fin m → E) →ₗ[E] (Fin k → E))
    (hA : Function.Surjective A) (B : (Fin R → E) →ₗ[E] (Fin k → E)) (b : Fin k → E) :
    ((univ.filter fun z => A (H m z) + B z = b).card : ℚ) ≤
      ((m+1:ℕ):ℚ)^k / (Fintype.card E : ℚ)^k * Fintype.card (Fin R → E) := by
  apply average hk A _ _ B b
  intro B' b'
  have hQ : (Fintype.card E : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero _ hQ),
    ← Nat.cast_pow]
  exact Nat.cast_le.mpr (core k h1 A hA B' b')

theorem sharp_to_direction (R : ℕ)
    (core : ∀ k : ℕ, 1 ≤ k → ∀ A : (Fin m → E) →ₗ[E] (Fin k → E),
      Function.Surjective A → ∀ (B : (Fin k → E) →ₗ[E] (Fin k → E)) (b : Fin k → E),
      (univ.filter fun z => A (H m z) + B z = b).card ≤ (m+1)^k) :
    Direction E m R := by
  apply direction R
  intro k hk A hA B b
  refine (core k hk A hA B b).trans ?_
  have hp : (m+1)^k = ∏ _i : Fin k, (m+1 : ℕ) := by simp
  rw [hp]
  exact prod_le_prod (fun i _ => by omega)

end CST2.DirectionSlices
#print axioms CST2.DirectionSlices.append_eq
#print axioms CST2.DirectionSlices.H_append
#print axioms CST2.DirectionSlices.restrict_eq
#print axioms CST2.DirectionSlices.cost_identity
#print axioms CST2.DirectionSlices.average
#print axioms CST2.DirectionSlices.direction
#print axioms CST2.DirectionSlices.sharp
#print axioms CST2.DirectionSlices.sharp_to_direction
