import V17Core

/-! One empirical entropy certificate simultaneously covers every
admissible family and every center. The penalty is supplied in its
exact rational representation, with equality after embedding in ℝ. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Instances
open V17Core V16Lists ProductAverage

variable {X B Y : Type} [Fintype X] [Fintype B] [Fintype Y]
    {e : Cost} {q : ℕ} (M : Model X B Y e q)

def mass (R : Finset X) (w : Fin e.n → B) (y : Fin e.n → Y) : ℚ :=
  ∑ i, ((R.filter (M.hit (w i) (y i))).card : ℚ) / e.m

def Cert : Prop :=
  prob (fun w : Fin e.n → B => ¬ (∀ R, M.ok R → ∀ y : Fin e.n → Y,
    ∀ penalty : ℚ, (penalty:ℝ) = ∑ i, M.fee (w i) R →
      entropy e (mass M R w y) penalty)) ≤ 1/2^160

theorem mono {A : Type} [Fintype A] (P Q : A → Prop)
    (h : ∀ w, P w → Q w) : prob P ≤ prob Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,h w (mem_filter.mp hw).2⟩

theorem apply_cert (h : Cert M) (P : (Fin e.n → B) → Prop)
    (suff : ∀ w, (∀ R, M.ok R → ∀ y : Fin e.n → Y,
       ∀ penalty : ℚ, (penalty:ℝ) = ∑ i, M.fee (w i) R →
          entropy e (mass M R w y) penalty) → P w) :
    prob (fun w => ¬ P w) ≤ 1/2^160 := by
  refine le_trans ?_ h
  exact mono _ _ (fun w hw ok => hw (suff w ok))

end CST2.V17Instances
