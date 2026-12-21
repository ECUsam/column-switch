import Theorem44

/-! The qualitative and quantitative forms of quartic separation.
A separating draw can depend on the pair of messages. The ensemble
obtained for the quantitative guarantee may be a different one. -/

open Polynomial Finset
open scoped Classical
noncomputable section
namespace CST2.Early
open Readout
variable {E : Type} [Field E] {n : ℕ}

/-- In a uniform finite ensemble, each unequal pair collides with probability
strictly below one. Invariance lets us test this at zero weights. -/
def WeaklySeparates (n : ℕ) (ℓ : E[X] →ₗ[E] E) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (j : Ω → Fin n → E[X]),
    (∀ z, Degree.Allowed (j z) 4 ∧ Degree.Invariant (j z) ℓ) ∧
    ∀ (x y : Msg E n), x ≠ y → ∃ z, value ℓ (j z) 0 x ≠ value ℓ (j z) 0 y

/-- A diagonal witness suffices for necessity. The full ensemble in the
classification theorem then gives a collision bound of 1 / |E|. -/
theorem separating_iff [Fintype E] [NeZero n] (ℓ : E[X] →ₗ[E] E) :
    WeaklySeparates n ℓ ↔ Attainable n ℓ := by
  constructor
  · rintro ⟨Ω, _, _, j, hj, hsep⟩
    let u : Fin n → E := fun _ => 1
    have hxy : ((u,u) : Msg E n) ≠ (0,0) := by
      intro he
      exact one_ne_zero (congrFun (congrArg Prod.fst he) (0 : Fin n))
    obtain ⟨z, hz⟩ := hsep _ _ hxy
    apply (classification ℓ).mpr
    refine ⟨ℓ (X^3), ℓ (X^4), ?_, Degree.classification (hj z).2⟩
    intro hzero
    have blind : ∀ v : Fin n → E, value ℓ (j z) 0 (v,v) = 0 :=
      Degree.quartic_blind (hj z).1 (hj z).2 hzero 0 0
    exact hz ((blind u).trans (blind 0).symm)
  · rintro ⟨Ω, inst, ne, j, hj, hb⟩
    refine ⟨Ω, inst, ne, j, hj, ?_⟩
    intro x y hxy
    by_contra hn
    have hall : ∀ z, value ℓ (j z) 0 x = value ℓ (j z) 0 y :=
      fun z => by_contra fun h => hn ⟨z, h⟩
    have hc := hb (fun _ _ => 0) _ _ hxy
    simp only [hall, filter_true, card_univ] at hc
    have hlt : 1 * Fintype.card Ω < Fintype.card E * Fintype.card Ω :=
      Nat.mul_lt_mul_of_pos_right Fintype.one_lt_card Fintype.card_pos
    rw [one_mul] at hlt
    exact hlt.not_ge hc

theorem third_form : Form (lcoeff E 3) 1 0 := by
  intro p _
  rw [one_mul, zero_mul, add_zero]
  rfl

/-- The protocol's plain cubic coefficient is an attainable quartic reader. -/
theorem third_attainable [Fintype E] [NeZero n] :
    Attainable n (lcoeff E 3) :=
  (classification _).mpr ⟨1, 0, one_ne_zero, third_form⟩

/-- The same reader with the economical seed, allowing weights to be
chosen separately for each draw and candidate. -/
theorem third_seeded [Fintype E] (r : ℕ)
    (w : E × (Fin r → E) → Msg E n → Msg E n)
    {x y : Msg E n} (hxy : x ≠ y) :
    (univ.filter fun z => key n r (lcoeff E 3) w z x =
      key n r (lcoeff E 3) w z y).card ≤
        Fintype.card (Fin r → E) * (n+n+1) :=
  seeded_pair one_ne_zero third_form r w hxy

end CST2.Early
#print axioms CST2.Early.separating_iff
#print axioms CST2.Early.third_form
#print axioms CST2.Early.third_attainable
#print axioms CST2.Early.third_seeded
