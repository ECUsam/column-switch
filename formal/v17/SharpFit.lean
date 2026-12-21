import SingleReply

/-! Transport the uniform power bound from the direction count through
the existing quotient, fixed-witness and ordered-tuple arguments. The
set of admissible witnesses and all reply constraints stay unchanged. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.SharpFit
set_option maxHeartbeats 1400000

def cost (Q m k : ℕ) : ℚ := ((m+1 : ℕ) : ℚ)^k / (Q : ℚ)^k

def StrongDirection (E : Type) [Field E] [Fintype E] (m R : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ R → ∀ A : (Fin m → E) →ₗ[E] (Fin k → E),
    Function.Surjective A → ∀ (B : (Fin R → E) →ₗ[E] (Fin k → E)) (b : Fin k → E),
      ((univ.filter fun z => A (Eliminate.H m z) + B z = b).card : ℚ) ≤
        cost (Fintype.card E) m k * Fintype.card (Fin R → E)

theorem cost_nonneg (Q m k : ℕ) : 0 ≤ cost Q m k :=
  div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)

section
variable {E : Type} [Field E] {m R j a : ℕ}

/-- Eliminate the free columns with the original quotient map. -/
theorem project [Fintype E] (dir : StrongDirection E m R) (hj : j ≤ R+a)
    (G : (Fin m → E) →ₗ[E] (Fin j → E)) (F : Submodule E (Fin j → E))
    (hf : finrank E F ≤ a) (hfull : LinearMap.range G ⊔ F = ⊤)
    (B : (Fin R → E) →ₗ[E] (Fin j → E)) (b : Fin j → E)
    (S : Finset (Fin R → E))
    (hs : ∀ z ∈ S, G (Eliminate.H m z) + B z - b ∈ F) :
    (S.card : ℚ) ≤ cost (Fintype.card E) m (j-a) * Fintype.card (Fin R → E) := by
  by_cases hz : j-a = 0
  · rw [hz]
    simpa [cost] using (Nat.cast_le (α := ℚ)).mpr (card_le_univ S)
  obtain ⟨L,hL,hkill⟩ := Eliminate.eliminate G F hf hfull
  apply le_trans _ (dir (j-a) (by omega) (by omega)
    (L.comp G) hL (L.comp B) (L b))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have h := hkill _ (hs z hz)
  rw [map_sub, map_add, sub_eq_zero] at h
  exact h

end

section
open Fit RowSpan
variable {E P V : Type} [Field E] [AddCommGroup V] [Module E V] {R m j : ℕ}

/-- A fixed independent tuple may be fit by a seed-dependent reply. -/
theorem bound [Fintype E] [FiniteDimensional E V] (first : Bool) (r : P → E) (y : P → V)
    (D : (Fin m → E) →ₗ[E] ((V →ₗ[E] E) × (V →ₗ[E] E)))
    (B : (Fin R → E) →ₗ[E] (P → E)) (b : P → E) (w : Fin j → P)
    (dir : StrongDirection E m R) (hd : Function.Surjective D)
    (hj : j ≤ R + (if first then 4 else 3))
    (hli : LinearIndependent E (doubled r (point r y) ∘ w))
    (S : Finset (Fin R → E))
    (hs : ∀ z ∈ S, ∃ g, ∀ i, fits first r y D B b z g (w i)) :
    (S.card : ℚ) ≤ cost (Fintype.card E) m (j-(if first then 4 else 3)) *
      Fintype.card (Fin R → E) := by
  let Bw : (Fin R → E) →ₗ[E] (Fin j → E) :=
    { toFun := fun z i => B z (w i)
      map_add' := by intro a b; funext i; simp
      map_smul' := by intro a b; funext i; simp }
  apply project dir hj (direction r y D w) (free first (r ∘ w))
    (free_dimension ..) (full first r y D w hd hli) Bw (b ∘ w) S
  intro z hz
  obtain ⟨g,hg⟩ := hs z hz
  convert free_mem first (r ∘ w) g using 1
  funext i
  exact hg i

end

open Witness RowSpan Retain Exceptional

def p (strong first : Bool) (Q n Z T L m R : ℕ) (S : ℕ → ℕ) : ℚ :=
  let a := SingleReply.free first
  let J := R+a
  ∑ j ∈ Icc 2 J, count strong Q n L (rate n Z T) S J j *
    cost Q m (j-a) / WitnessMass.denom S j

variable {E P V I U : Type} [Field E] [Fintype E] [AddCommGroup V] [Module E V]
  [FiniteDimensional E V] [AddCommGroup U] [Module E U] [Fintype I] [Fintype P]
  {r : P → E} {y : P → V} {D : I → V →ₗ[E] U} {F₀ F₁ : I → U}
  {present : Finset I} {Z T L m R : ℕ} {S : ℕ → ℕ}

/-- Conditional count on a slice, first or later fold, printed or
strengthened rank cutoff. The power estimate is explicit. -/
theorem normalized (strong first : Bool) (h : Data r y D F₀ F₁ present Z T L)
    (dir : StrongDirection E m R) (hs : Schedule S (R + SingleReply.free first))
    (G : (Fin m → E) →ₗ[E] ((V →ₗ[E] E) × (V →ₗ[E] E)))
    (hd : Function.Surjective G)
    (B : (Fin R → E) →ₗ[E] (P → E)) (b : P → E) :
    ((event r (Fit.fits first r y G B b) (S (R+SingleReply.free first))).card:ℚ) ≤
      p strong first (Fintype.card E) (Fintype.card I) Z T L m R S *
        Fintype.card (Fin R → E) := by
  let J := R+SingleReply.free first
  let W := witnesses r y strong (Fintype.card I) (rate (Fintype.card I) Z T) S J
  let fit := Fit.fits first r y G B b
  refine WitnessMass.bound W (linked fit) J S hs.inc
    (count strong (Fintype.card E) (Fintype.card I) L (rate (Fintype.card I) Z T) S J)
    (fun j => cost (Fintype.card E) m (j-SingleReply.free first)) _
    (lower h strong hs fit) (fun j _ => upper h strong S J j)
    (fun _ _ => cost_nonneg ..) ?_
  intro j hj w hw
  apply bound first r y G B b w dir hd (mem_Icc.mp hj).2 (mem_witnesses.mp hw).1
  exact fun _ hz => (mem_filter.mp hz).2

end CST2.SharpFit
#print axioms CST2.SharpFit.cost_nonneg
#print axioms CST2.SharpFit.project
#print axioms CST2.SharpFit.bound
#print axioms CST2.SharpFit.normalized
