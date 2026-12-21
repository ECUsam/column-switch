import Switch
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Module.Basic

/-!
The necessary part of Theorem 4.4, over an arbitrary field.
The correction J is fixed independently of the weight and the message.
All degree bounds are for formal polynomials. The diagonal argument
uses a degree shift and does not assume that J has a special form.
-/

noncomputable section
open Polynomial
namespace CST2.Degree

variable {I E : Type} [Field E] [Fintype I]

/-- Reply with arbitrary polynomial correction, including the zero correction. -/
def reply (J : I → E[X]) (w₀ w₁ x₀ x₁ : I → E) : E[X] :=
  ∑ i, (Switch.fold (w₀ i) (w₁ i) + J i) * Switch.fold (x₀ i) (x₁ i)

/-- Admissibility concerns all inputs and all weights for a single fixed J. -/
def Allowed (J : I → E[X]) (d : ℕ) : Prop :=
  (∀ i, (J i).eval 0 = 0 ∧ (J i).eval 1 = 0) ∧
  ∀ w₀ w₁ x₀ x₁, (reply J w₀ w₁ x₀ x₁).natDegree ≤ d

/-- An early functional is insensitive to replacing the pair of weights by zero. -/
def Invariant (J : I → E[X]) (ℓ : E[X] →ₗ[E] E) : Prop :=
  ∀ w₀ w₁ x₀ x₁, ℓ (reply J w₀ w₁ x₀ x₁) = ℓ (reply J 0 0 x₀ x₁)

variable {J : I → E[X]} {ℓ : E[X] →ₗ[E] E}

theorem invariant_iff_updates :
    Invariant J ℓ ↔ ∀ w₀ w₁ x₀ x₁ d₀ d₁,
    ℓ (reply J (w₀ + d₀) (w₁ + d₁) x₀ x₁) = ℓ (reply J w₀ w₁ x₀ x₁) := by
  constructor
  · intro hi w₀ w₁ x₀ x₁ d₀ d₁
    exact (hi _ _ _ _).trans (hi _ _ _ _).symm
  · intro h w₀ w₁ x₀ x₁
    simpa using h 0 0 x₀ x₁ w₀ w₁

/-- A single coordinate realizes any product of affine polynomials as a weight update. -/
theorem kills_product [Nonempty I] (hi : Invariant J ℓ) (a b c d : E) :
    ℓ (Switch.fold a b * Switch.fold c d) = 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  let e (r : E) : I → E := fun j => if j = i then r else 0
  have hd : reply J (e a) (e b) (e c) (e d) - reply J 0 0 (e c) (e d) =
      Switch.fold a b * Switch.fold c d := by
    unfold reply
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [e, Switch.fold]
      ring
    · intro j _ hj
      simp [e, hj, Switch.fold]
    · simp
  rw [← hd, map_sub, hi, sub_self]

theorem kills_low [Nonempty I] (hi : Invariant J ℓ) :
    ℓ 1 = 0 ∧ ℓ X = 0 ∧ ℓ (X^2) = 0 := by
  have h₀ : Switch.fold (1:E) 1 = 1 := by simp [Switch.fold]
  have h₁ : Switch.fold (0:E) 1 = X := by simp [Switch.fold]
  exact ⟨by simpa [h₀] using kills_product hi 1 1 1 1,
         by simpa [h₀,h₁] using kills_product hi 1 1 0 1,
         by simpa [h₁,pow_two] using kills_product hi 0 1 0 1⟩

/-- Identify the functional on the whole space of degree at most four. -/
theorem classification [Nonempty I] (hi : Invariant J ℓ) (p : E[X])
    (hp : p.natDegree ≤ 4) :
    ℓ p = ℓ (X^3) * p.coeff 3 + ℓ (X^4) * p.coeff 4 := by
  obtain ⟨h₀,h₁,h₂⟩ := kills_low hi
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 5) (by omega)]
  simp only [map_add, map_zero, ← smul_eq_C_mul, map_smul, smul_eq_mul, Finset.sum_range_succ,
    Finset.sum_range_zero, pow_zero, pow_one, h₀, h₁, h₂]
  ring

/-- Multiplying a zero-weight diagonal reply by X produces the reply on (0,u).
This forces the top coefficient of every such diagonal reply to be zero. -/
theorem diagonal_top {d : ℕ} (ha : Allowed J d) (u : I → E) :
    (reply J 0 0 u u).coeff d = 0 := by
  have hshift : reply J 0 0 u u * X = reply J 0 0 0 u := by
    unfold reply
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Switch.fold, Pi.zero_apply, map_zero]
    ring
  rw [← coeff_mul_X, hshift]
  exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (ha.2 0 0 0 u))

theorem cubic_blind [Nonempty I] (ha : Allowed J 3) (hi : Invariant J ℓ)
    (w₀ w₁ u : I → E) : ℓ (reply J w₀ w₁ u u) = 0 := by
  have ht := ha.2 0 0 u u
  have h₄ : (reply J 0 0 u u).coeff 4 = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ht)
  rw [hi, classification hi _ (by omega), diagonal_top ha, h₄]
  simp

theorem degree_le_three_blind [Nonempty I] {d : ℕ} (hd : d ≤ 3)
    (ha : Allowed J d) (hi : Invariant J ℓ) (w₀ w₁ u : I → E) :
    ℓ (reply J w₀ w₁ u u) = 0 :=
  cubic_blind ⟨ha.1, fun a b c e => (ha.2 a b c e).trans hd⟩ hi w₀ w₁ u

theorem quartic_blind [Nonempty I] (ha : Allowed J 4) (hi : Invariant J ℓ)
    (hz : ℓ (X^3) = 0) (w₀ w₁ u : I → E) :
    ℓ (reply J w₀ w₁ u u) = 0 := by
  rw [hi, classification hi _ (ha.2 0 0 u u), hz, diagonal_top ha]
  simp

/-- The explicit quartic construction instantiates the same model. -/
def correction (h₀ h₁ : I → E) (i : I) : E[X] :=
  X * (1 - X) * (C (h₀ i) + X * C (h₁ i))

theorem reply_correction (w₀ w₁ x₀ x₁ h₀ h₁ : I → E) :
    reply (correction h₀ h₁) w₀ w₁ x₀ x₁ =
      Switch.reply w₀ w₁ x₀ x₁ h₀ h₁ := rfl

theorem correction_allowed (h₀ h₁ : I → E) : Allowed (correction h₀ h₁) 4 := by
  constructor
  · intro i
    simp [correction]
  intro w₀ w₁ x₀ x₁
  rw [reply_correction, Switch.expansion]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  split_ifs <;> first | omega | simp

theorem quartic_invariant {A B : E}
    (hl : ∀ p : E[X], p.natDegree ≤ 4 → ℓ p = A*p.coeff 3 + B*p.coeff 4)
    (h₀ h₁ : I → E) : Invariant (correction h₀ h₁) ℓ := by
  intro w₀ w₁ x₀ x₁
  have h := (correction_allowed h₀ h₁).2
  rw [hl _ (h _ _ _ _),hl _ (h 0 0 _ _),reply_correction,reply_correction]
  have hi := Switch.invariant 0 0 x₀ x₁ h₀ h₁ w₀ w₁
  simp only [zero_add] at hi
  rw [hi.1,hi.2]

/-- Invariance for one arbitrary fixed correction is equivalent to this
classification on degree at most four. No degree hypothesis on J is needed
for the equivalence, since differences caused by updates are quadratic. -/
theorem invariant_iff_classification [Nonempty I] :
    Invariant J ℓ ↔ ∀ p : E[X], p.natDegree ≤ 4 →
      ℓ p = ℓ (X^3) * p.coeff 3 + ℓ (X^4) * p.coeff 4 := by
  refine ⟨fun hi => classification hi, fun hl w₀ w₁ x₀ x₁ => ?_⟩
  have hd : reply J w₀ w₁ x₀ x₁ - reply J 0 0 x₀ x₁ =
      reply (correction 0 0) w₀ w₁ x₀ x₁ := by
    unfold reply
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Switch.fold, correction]
    ring
  rw [← sub_eq_zero, ← map_sub, hd, quartic_invariant hl 0 0]
  simp [reply, correction, Switch.fold]

/-- The explicit linear functional for the constructive direction. -/
def reader (A B : E) : E[X] →ₗ[E] E :=
  A • lcoeff E 3 + B • lcoeff E 4

theorem reader_apply (A B : E) (p : E[X]) :
    reader A B p = A * p.coeff 3 + B * p.coeff 4 := rfl

theorem reader_invariant (A B : E) (h₀ h₁ : I → E) :
    Invariant (correction h₀ h₁) (reader A B) :=
  quartic_invariant (A := A) (B := B) (fun p _ => reader_apply A B p) h₀ h₁

end CST2.Degree
#print axioms CST2.Degree.invariant_iff_updates
#print axioms CST2.Degree.kills_product
#print axioms CST2.Degree.kills_low
#print axioms CST2.Degree.classification
#print axioms CST2.Degree.diagonal_top
#print axioms CST2.Degree.cubic_blind
#print axioms CST2.Degree.degree_le_three_blind
#print axioms CST2.Degree.quartic_blind
#print axioms CST2.Degree.reply_correction
#print axioms CST2.Degree.correction_allowed
#print axioms CST2.Degree.quartic_invariant
#print axioms CST2.Degree.invariant_iff_classification
#print axioms CST2.Degree.reader_apply
#print axioms CST2.Degree.reader_invariant
