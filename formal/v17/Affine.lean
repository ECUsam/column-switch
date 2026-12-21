import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.Card

/-!
Appendix A.1. An affine family of exceptional folds has at most one
point per leaf. Two common ways to obtain such a family are interpolation
on a separating family of code coordinates and scalar duality.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.Affine

variable {E P I V U : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup U] [Module E U]

def hit (r : P → E) (y : P → V) (D : I → V →ₗ[E] U)
    (F₀ F₁ : I → U) (present : Finset I) (i : I) (x : P) : Prop :=
  i ∈ present ∧ D i (y x) = (1 - r x) • F₀ i + r x • F₁ i

def NoLift (r : P → E) (y : P → V) (D : I → V →ₗ[E] U)
    (F₀ F₁ : I → U) (present : Finset I) (x : P) : Prop :=
  ¬ ∃ a b : V, y x = (1 - r x) • a + r x • b ∧
    ∀ i, hit r y D F₀ F₁ present i x → D i a = F₀ i ∧ D i b = F₁ i

def On (r : P → E) (y : P → V) (s : Finset P) : Prop :=
  ∃ a b : V, ∀ x ∈ s, y x = (1 - r x) • a + r x • b

variable {r : P → E} {y : P → V} {D : I → V →ₗ[E] U}
  {F₀ F₁ : I → U} {present : Finset I} {s : Finset P}

theorem expand (t : E) (a b : V) :
    (1 - t) • a + t • b = a + t • (b - a) := by
  rw [sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc]

/-- Two distinct evaluations determine the endpoints, in any characteristic. -/
theorem two_values {t u : E} {a b c d : V} (htu : t ≠ u)
    (ht : (1 - t) • a + t • b = (1 - t) • c + t • d)
    (hu : (1 - u) • a + u • b = (1 - u) • c + u • d) :
    a = c ∧ b = d := by
  simp only [expand] at ht hu
  have eq : (t - u) • (b - a) = (t - u) • (d - c) := by
    simpa only [sub_smul, add_sub_add_left_eq_sub] using congrArg₂ (· - ·) ht hu
  have slope := smul_right_injective V (sub_ne_zero.mpr htu) eq
  rw [slope] at ht
  have h := add_right_cancel ht
  rw [h] at slope
  exact ⟨h, by simpa only [sub_add_cancel] using congrArg (· + c) slope⟩

theorem interpolate {t u : E} (htu : t ≠ u) (v w : V) :
    ∃ a b : V, v = (1 - t) • a + t • b ∧ w = (1 - u) • a + u • b := by
  let m := (u - t)⁻¹ • (w - v)
  let a := v - t • m
  refine ⟨a, a + m, ?_, ?_⟩
  · rw [expand, add_sub_cancel_left]
    exact (sub_add_cancel _ _).symm
  · rw [expand, add_sub_cancel_left]
    change w = v - t • m + u • m
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    rw [show (u - t) • m = w - v from smul_inv_smul₀ (sub_ne_zero.mpr htu.symm) _,
      add_sub_cancel]

/-- This includes the empty and singleton cases, with no lower bound on
the number of available coordinate maps. -/
theorem of_tests {J : Type} (hr : Function.Injective r) (f : J → V →ₗ[E] U)
    (hsep : ∀ v w : V, (∀ j, f j v = f j w) → v = w)
    (ht : ∀ j, ∃ a b : U, ∀ x ∈ s, f j (y x) = (1 - r x) • a + r x • b) :
    On r y s := by
  by_cases hs : 1 < s.card
  · obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hs
    have hne := hr.ne hpq
    obtain ⟨a,b,ha,hb⟩ := interpolate hne (y p) (y q)
    refine ⟨a,b,?_⟩
    intro x hx
    apply hsep
    intro j
    obtain ⟨c,d,hj⟩ := ht j
    have hp' := hj p hp
    have hq' := hj q hq
    rw [ha, map_add, map_smul, map_smul] at hp'
    rw [hb, map_add, map_smul, map_smul] at hq'
    obtain ⟨e₀,e₁⟩ := two_values hne hp' hq'
    rw [map_add, map_smul, map_smul, e₀, e₁, hj x hx]
  · by_cases h : s.Nonempty
    · obtain ⟨x,hx⟩ := h
      refine ⟨y x,y x,?_⟩
      intro z hz
      rw [card_le_one.mp (le_of_not_gt hs) z hz x hx, expand, sub_self, smul_zero, add_zero]
    · exact ⟨0,0,fun _ hx => (h ⟨_,hx⟩).elim⟩

theorem of_dual (hr : Function.Injective r)
    (hd : ∀ ℓ : V →ₗ[E] E, ∃ A B : E, ∀ x ∈ s, ℓ (y x) = A + B * r x) :
    On r y s := by
  apply of_tests hr (fun ℓ : V →ₗ[E] E => ℓ)
  · intro v w h
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff E _).mp
    intro ℓ
    rw [map_sub, h ℓ, sub_self]
  · intro ℓ
    obtain ⟨A,B,h⟩ := hd ℓ
    refine ⟨A,A+B,?_⟩
    intro x hx
    rw [h x hx, expand, add_sub_cancel_left, smul_eq_mul, mul_comm]

variable [Fintype I]

/-- A leaf which is not an identity on the interpolated graph can be
charged at only one challenge. NoLift supplies such a leaf for every point. -/
theorem bound (hr : Function.Injective r)
    (hn : ∀ x ∈ s, NoLift r y D F₀ F₁ present x) (ha : On r y s) :
    s.card ≤ Fintype.card I := by
  obtain ⟨a,b,h⟩ := ha
  have hex : ∀ x : s, ∃ i, hit r y D F₀ F₁ present i x ∧
      ¬ (D i a = F₀ i ∧ D i b = F₁ i) := by
    intro x
    by_contra hm
    apply hn x x.property
    exact ⟨a,b,h x x.property,fun i hi => by_contra fun he => hm ⟨i,hi,he⟩⟩
  choose f hf hf' using hex
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro x z hxz
  apply Subtype.ext
  by_contra hx
  apply hf' x
  have he := (hf x).2
  have he' := (hf z).2
  rw [h x x.property, map_add, map_smul, map_smul] at he
  rw [← hxz, h z z.property, map_add, map_smul, map_smul] at he'
  exact two_values (hr.ne hx) he he'

theorem common {Z : ℕ} (hr : Function.Injective r)
    (hn : ∀ x ∈ s, NoLift r y D F₀ F₁ present x)
    (hdist : ∀ h : Finset I, Z < h.card → ∀ a b : V, (∀ i ∈ h, D i a = D i b) → a = b)
    {h : Finset I} (hh : Z < h.card)
    (hmatch : ∀ i ∈ h, ∀ x ∈ s, hit r y D F₀ F₁ present i x) :
    s.card ≤ Fintype.card I := by
  apply bound hr hn
  apply of_tests hr (fun i : h => D i)
  · exact fun v w hv => hdist h hh v w fun i hi => hv ⟨i,hi⟩
  · exact fun i => ⟨F₀ i,F₁ i,fun x hx => (hmatch i i.property x hx).2⟩

end CST2.Affine

#print axioms CST2.Affine.expand
#print axioms CST2.Affine.two_values
#print axioms CST2.Affine.interpolate
#print axioms CST2.Affine.of_tests
#print axioms CST2.Affine.of_dual
#print axioms CST2.Affine.bound
#print axioms CST2.Affine.common
