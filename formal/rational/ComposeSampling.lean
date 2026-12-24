import ComposeRead

/-!
Counting repeated draws as ordered tuples. A fixed small support can
contain at most its size to the number of draws many tuples. With the
indices fixed, replacing an independently weighted nonzero coordinate
injects the affine zero set times the field into the whole weight space.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Compose

variable {n m b : ℕ} {F : Type} [Field F] [Fintype F]

abbrev Indices (n m : ℕ) := Fin m → Fin n
abbrev Weights (F : Type) (m : ℕ) := Fin m → F

/-- The product can include repeats. No assumption about sorted authentication
data, or about the number of distinct indices in a tuple, is made. -/
theorem everyHit (hn : 0 < n) (S : Finset (Fin n)) (E : Indices n m → Prop)
    (hit : ∀ a, E a → S.card ≤ b ∧ ∀ j, a j ∈ S) :
    (∑ a, flag (E a)) ≤ (Fintype.card (Indices n m) : ℚ) * ((b : ℚ) / n)^m := by
  unfold flag Indices
  rw [sum_boole, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, div_pow, mul_div_cancel₀ _ (by positivity), ← Nat.cast_pow, Nat.cast_le]
  by_cases h : S.card ≤ b
  · let f : {a // E a} → (Fin m → S) := fun a j => ⟨a.val j, (hit a.val a.property).2 j⟩
    have inj : Function.Injective f := by
      intro a d eq
      exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun eq j))
    have size := Fintype.card_le_of_injective f inj
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at size
    exact size.trans (Nat.pow_le_pow_left h m)
  · have none : ∀ a, ¬ E a := fun a p => h (hit a p).1
    simp [none]

def cancels (e : F) (u : Weights F m) (v : Weights F m) : Prop :=
  (e ≠ 0 ∨ ∃ j, u j ≠ 0) ∧ e + (∑ j, v j * u j) = 0

/-- A nonzero constant with all coefficients zero has no zero. Otherwise
one of the random weights is uniquely determined by the others. -/
theorem weighted (e : F) (u : Weights F m) :
    (∑ v, flag (cancels e u v)) ≤
      (Fintype.card (Weights F m) : ℚ) * (1 / Fintype.card F) := by
  have hq : 0 < (Fintype.card F : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases d : ∃ j, u j ≠ 0
  · obtain ⟨j, hj⟩ := d
    let f : {v // cancels e u v} × F → Weights F m :=
      fun z => Function.update z.1.val j z.2
    have inj : Function.Injective f := by
      rintro ⟨v, a⟩ ⟨w, c⟩ eq
      change Function.update v.val j a = Function.update w.val j c at eq
      have off (l : Fin m) (ne : l ≠ j) : v.val l = w.val l := by
        simpa [ne] using congrFun eq l
      have same : (∑ l ∈ univ.erase j, v.val l * u l) =
          ∑ l ∈ univ.erase j, w.val l * u l :=
        sum_congr rfl fun l hl => congrArg (· * u l) (off l (mem_erase.mp hl).1)
      have sums := add_left_cancel (v.property.2.trans w.property.2.symm)
      rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ (fun l => w.val l * u l)
        (mem_univ j), same] at sums
      refine Prod.ext (Subtype.ext (funext fun l => ?_)) ?_
      · by_cases h : l = j
        · subst l
          exact mul_right_cancel₀ hj (add_left_cancel sums)
        exact off l h
      · simpa using congrFun eq j
    have size := Fintype.card_le_of_injective f inj
    rw [Fintype.card_prod, Fintype.card_subtype] at size
    unfold flag
    rw [sum_boole, ← mul_div_assoc, mul_one, le_div_iff₀ hq]
    exact_mod_cast size
  · have none (v : Weights F m) : ¬ cancels e u v := by
      rintro ⟨nz, eq⟩
      have zero (j : Fin m) : u j = 0 := not_not.mp fun h => d ⟨j, h⟩
      exact (nz.resolve_right d) (by simpa only [zero, mul_zero, sum_const_zero, add_zero] using eq)
    simp only [flag, ite_eq_right (none _), sum_const_zero]
    positivity

/-- A common residual label fixes the support. After the draws, the
coefficients may depend on the entire ordered tuple, including its repeats. -/
theorem sampled (hn : 0 < n) (S : Finset (Fin n))
    (e : Indices n m → F) (u : Indices n m → Weights F m)
    (E : Indices n m × Weights F m → Prop)
    (cover : ∀ a v, E (a, v) → (S.card ≤ b ∧ ∀ j, a j ∈ S) ∨ cancels (e a) (u a) v) :
    (∑ z, flag (E z)) ≤ (Fintype.card (Indices n m × Weights F m) : ℚ) *
      (((b : ℚ) / n)^m + 1 / Fintype.card F) := by
  let H := fun a : Indices n m => S.card ≤ b ∧ ∀ j, a j ∈ S
  let q : ℚ := Fintype.card (Weights F m)
  have localBound (a : Indices n m) :
      (∑ v, flag (E (a, v))) ≤ q * flag (H a) + q * (1 / Fintype.card F) := by
    have one (v : Weights F m) :
        flag (E (a, v)) ≤ flag (H a) + flag (cancels (e a) (u a) v) := by
      by_cases hh : E (a, v)
      · rcases cover a v hh with h | h
        · exact (flag_le_one _).trans (le_add_of_le_of_nonneg
            (by simp [flag, show H a from h]) (flag_nonneg _))
        · exact (flag_le_one _).trans (le_add_of_nonneg_of_le (flag_nonneg _)
            (by simp [flag, h]))
      · exact le_trans (by simp [flag, hh] : flag (E (a, v)) ≤ 0)
          (add_nonneg (flag_nonneg _) (flag_nonneg _))
    refine le_trans (sum_le_sum fun v _ => one v) ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]
    exact add_le_add le_rfl (weighted (e a) (u a))
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  refine le_trans (sum_le_sum fun a _ => localBound a) ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
  have hp : 0 ≤ q := Nat.cast_nonneg _
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (everyHit hn S H (fun _ h => h)) hp) le_rfl) ?_
  unfold q
  exact le_of_eq (by ring)

variable {Y Z D : Type} [Fintype Y] [Fintype Z] [Fintype D]

/-- Transfer a per-label counting argument to a decomposed address. -/
theorem residual (view : Y ≃ Z × D) (E : Y → Prop) (cost : ℚ)
    (bound : ∀ z, (∑ d, flag (E (view.symm (z, d)))) ≤ (Fintype.card D : ℚ) * cost) :
    (∑ a, flag (E a)) ≤ (Fintype.card Y : ℚ) * cost := by
  rw [← Equiv.sum_comp view.symm (fun a => flag (E a)), Fintype.sum_prod_type,
    Fintype.card_congr view, Fintype.card_prod, Nat.cast_mul, mul_assoc,
    ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun z _ => bound z

end RationalSwitch.Compose

