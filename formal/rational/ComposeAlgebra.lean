import ComposeSampling
import SwitchRound
import TailDirect

/-!
From the existing polynomial root-count theorems to actual read laws.
An address may include arbitrary residual coins. All algebraic reference
data are fixed once those coins are fixed, including the two coefficients
of a quadratic or the first readout. The linkage *response* and its
authenticated positions may depend on the new point.
-/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace RationalSwitch.Compose
open Numeric ColumnSwitch ColumnSwitch.Tail

variable {F K R J : Type} [Field F] [Fintype K] [Fintype R] [Fintype J]

structure RoundData (F K : Type) where
  w₀ : K → F
  w₁ : K → F
  x₀ : K → F
  x₁ : K → F
  parent : F
  a : F
  b : F

def RoundData.collision (d : RoundData F K) (z : F) :=
  d.parent ≠ dot d.w₀ d.x₀ + dot d.w₁ d.x₁ ∧
  (reply d.parent d.a d.b).eval z = dot (line d.w₀ d.w₁ z) (line d.x₀ d.x₁ z)

theorem RoundData.fee [Fintype F] (d : RoundData F K) (E : F → Prop)
    (bad : ∀ z, E z → d.collision z) :
    (∑ z, flag (E z)) ≤ (Fintype.card F : ℚ) * (2 / Fintype.card F) := by
  have hp : 0 < (Fintype.card F : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold flag
  rw [sum_boole, mul_div_cancel₀ _ hp.ne']
  by_cases he : ∃ z, E z
  · obtain ⟨z, hz⟩ := he
    have hb := round_bound d.w₀ d.w₁ d.x₀ d.x₁ d.parent d.a d.b (bad z hz).1
      (univ.filter E) (fun w hw => (bad w (mem_filter.mp hw).2).2)
    exact_mod_cast hb
  · simp [not_exists.mp he]

/-- Validity of the common representation and the degree constraints
before the fresh full-degree point is revealed. -/
structure Readout (F R : Type) [Field F] (l : ℕ) where
  D : F[X]
  h : F[X]
  P : R → F[X]
  y : R → F
  θ : Fin 32 → F
  monic : D.Monic
  den : D.natDegree ≤ l
  num : ∀ j, (P j).natDegree < 32 * 32 + l
  low : h.natDegree < 32

def Readout.collision {l : ℕ} (d : Readout F R l) (J : Type) [Fintype J] (z : F) :=
  (∃ v < 32, d.h.coeff v ≠ direct d.D d.P d.y d.θ v) ∧
  ∃ (L : R → F[X]) (g : F[X]) (α : J → F) (U : R → J → F),
    Function.Injective α ∧
    (∀ j, (L j).natDegree ≤ 5) ∧ g.natDegree < 32 * 32 + 5 * 32 ∧
    (∀ j m, (d.P j).eval (α m) = d.D.eval (α m) * U j m) ∧
    (∀ m, g.eval (α m) = ∑ j, (L j).eval (α m ^ 32) * U j m) ∧
    (∀ j, (L j).eval z = d.y j) ∧
    d.h.eval z = ∑ u, d.θ u * (block u g).eval z

variable {k l c : Bool} {D : Type} [Fintype D]

theorem Readout.fee (d : Readout F R (degree c))
    (enough : 32 * 32 + degree c + 5 * 32 ≤ Fintype.card J)
    (points : D → F) (injective : Function.Injective points)
    (size : (Fintype.card D : ℚ) = (prime k)^6 - (prime k)^3 - (prime k)^2 + prime k)
    (E : D → Prop) (bad : ∀ z, E z → d.collision J (points z)) :
    (∑ z, flag (E z)) ≤ (Fintype.card D : ℚ) * link (prime k) (degree c) := by
  have pos : 0 < (Fintype.card D : ℚ) := size.symm ▸ (tailRates k c).1
  unfold flag link
  rw [sum_boole, ← size, mul_div_cancel₀ _ pos.ne']
  by_cases he : ∃ z, E z
  · obtain ⟨z, hz⟩ := he
    have hb := direct_binding (J := J) (show 0 < 32 by decide) 32 (degree c)
      d.D d.h d.P d.y d.θ d.monic d.den d.num d.low enough (bad z hz).1
      ((univ.filter E).image points) (by
        intro w hw
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
        exact (bad a (mem_filter.mp ha).2).2)
    rw [card_image_of_injective _ injective, show 32 + degree c - 1 = 31 + degree c by omega] at hb
    exact_mod_cast hb
  · rw [filter_eq_empty_iff.mpr (fun x _ => not_exists.mp he x), card_empty, Nat.cast_zero]
    positivity

variable {I O C X M Y Z : Type} [DecidableEq I] [Fintype Y] [Fintype Z]
  {r : Y → Trace I O C X M} {h : Y → History I} {i : I}

theorem ReadLaw.quadratic [Fintype F] (stage : Stage)
    (round : (∃ j, stage = .first j) ∨ (∃ j, stage = .last j))
    (one : fixed r i stage) (reached : ∀ a, i ∈ (h a).keys)
    (q : (Fintype.card F : ℚ) = (prime k)^6)
    (view : Y ≃ Z × F) (data : Z → RoundData F K)
    (bad : ∀ z x, (r (view.symm (z, x))).fault i → (data z).collision x) :
    ReadLaw k l c r h i := by
  have tag : stage ≠ .multiplier ∧ stage ≠ .head ∧ stage ≠ .tail := by
    rcases round with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp
  refine .ordinary stage tag one reached (residual view _ _ ?_)
  intro z
  have rate : stageRate k l c stage = 2 / (Fintype.card F : ℚ) := by
    rw [q]
    rcases round with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> rfl
  rw [rate]
  exact (data z).fee _ (bad z)

theorem ReadLaw.linkage (one : fixed r i .link) (reached : ∀ a, i ∈ (h a).keys)
    (view : Y ≃ Z × D) (data : Z → Readout F R (degree c))
    (enough : 32 * 32 + degree c + 5 * 32 ≤ Fintype.card J)
    (points : D → F) (injective : Function.Injective points)
    (size : (Fintype.card D : ℚ) = (prime k)^6 - (prime k)^3 - (prime k)^2 + prime k)
    (bad : ∀ z x, (r (view.symm (z, x))).fault i → (data z).collision J (points x)) :
    ReadLaw k l c r h i := by
  refine .ordinary .link (by simp) one reached (residual view _ _ ?_)
  intro z
  exact (data z).fee enough points injective size _ (bad z)

end RationalSwitch.Compose

