import Degree
import Readout
import Seed

/-! Theorem 4.4. Uniform finite experiments are written as counts.
The coefficient functional is specified only on the degree ≤ 4 subspace.
The unrestricted choice of correction distribution and the economical
seeded distribution are separate statements, including for tiny fields. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace CST2.Early
set_option maxHeartbeats 1200000

open Readout
variable {E : Type} [Field E] {n : ℕ}

def Form (ℓ : E[X] →ₗ[E] E) (A B : E) : Prop :=
  ∀ p : E[X], p.natDegree ≤ 4 → ℓ p = A*p.coeff 3 + B*p.coeff 4

def J (h : Fin (n+n) → E) :=
  Degree.correction (h ∘ Fin.castAdd n) (h ∘ Fin.natAdd n)

def value (ℓ : E[X] →ₗ[E] E) (j : Fin n → E[X]) (w x : Msg E n) :=
  ℓ (Degree.reply j w.1 w.2 x.1 x.2)

theorem score_eq {ℓ : E[X] →ₗ[E] E} {A B : E} (form : Form ℓ A B)
    (h : Fin (n+n) → E) (w x : Msg E n) :
    value ℓ (J h) w x = score A B h x := by
  have hd := (Degree.correction_allowed (h ∘ Fin.castAdd n) (h ∘ Fin.natAdd n)).2
  unfold value J
  rw [form _ (hd _ _ _ _)]
  exact from_coeffs A B h w x

variable [Fintype E]

/-- A finite nonempty ensemble with collision probability ≤ 1/Q.
The weight may depend on the draw and on the candidate. -/
def Attainable (n : ℕ) (ℓ : E[X] →ₗ[E] E) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (j : Ω → Fin n → E[X]),
    (∀ z, Degree.Allowed (j z) 4 ∧ Degree.Invariant (j z) ℓ) ∧
    ∀ (w : Ω → Msg E n → Msg E n) (x y : Msg E n), x ≠ y →
      Fintype.card E * (univ.filter fun z =>
        value ℓ (j z) (w z x) x = value ℓ (j z) (w z y) y).card ≤ Fintype.card Ω

/-- The separating linear functionals are exactly the forms with A ≠ 0.
Necessity uses only the fact that an unequal diagonal pair cannot always collide. -/
theorem classification [NeZero n] (ℓ : E[X] →ₗ[E] E) :
    Attainable n ℓ ↔ ∃ A B, A ≠ 0 ∧ Form ℓ A B := by
  constructor
  · rintro ⟨Ω, inst, ne, j, h, bound⟩
    let z := Classical.choice ne
    refine ⟨ℓ (X^3), ℓ (X^4), ?_, Degree.classification (h z).2⟩
    intro hz
    let u : Fin n → E := fun _ => 1
    have hxy : ((u,u) : Msg E n) ≠ (0,0) := by
      intro he
      exact one_ne_zero (congrFun (congrArg Prod.fst he) (0 : Fin n))
    have hb := bound (fun _ _ => 0) (u,u) (0,0) hxy
    have hd : ∀ t : Ω, ∀ v : Fin n → E,
        value ℓ (j t) 0 (v,v) = 0 :=
      fun t v => Degree.quartic_blind (h t).1 (h t).2 hz 0 0 v
    simp only [hd, filter_true, card_univ] at hb
    have hlt : 1 * Fintype.card Ω < Fintype.card E * Fintype.card Ω :=
      Nat.mul_lt_mul_of_pos_right Fintype.one_lt_card Fintype.card_pos
    rw [one_mul] at hlt
    exact hlt.not_ge hb
  · rintro ⟨A,B,ha,form⟩
    refine ⟨Fin (n+n) → E, inferInstance, inferInstance, J,
      fun h => ⟨Degree.correction_allowed _ _, Degree.quartic_invariant form _ _⟩, ?_⟩
    intro w x y hxy
    simp only [score_eq form]
    exact full_bound ha B hxy

/-- R = r+1. Split off z₀. The remaining r coordinates carry their
original indices 1,...,r. The message length is M = n+n. -/
def H (n r : ℕ) (z : E × (Fin r → E)) (i : Fin (n+n)) :=
  z.1 ^ (i.val+2) + ∑ k : Fin r, z.2 k ^ (i.val+(k.val+1)+2)

def key (n r : ℕ) (ℓ : E[X] →ₗ[E] E)
    (w : E × (Fin r → E) → Msg E n → Msg E n)
    (z : E × (Fin r → E)) (x : Msg E n) := value ℓ (J (H n r z)) (w z x) x

theorem seeded_pair {ℓ : E[X] →ₗ[E] E} {A B : E} (ha : A ≠ 0) (form : Form ℓ A B)
    (r : ℕ) (w : E × (Fin r → E) → Msg E n → Msg E n)
    {x y : Msg E n} (hxy : x ≠ y) :
    (univ.filter fun z => key n r ℓ w z x = key n r ℓ w z y).card ≤
      Fintype.card (Fin r → E) * (n+n+1) := by
  simp only [key, score_eq form, collision_iff]
  exact Seed.sliced (vec A B x - vec A B y)
    (fun t : Fin r → E => fun i => ∑ k : Fin r, t k ^ (i.val+(k.val+1)+2))
    (fun _ => 0) (sub_ne_zero.mpr (fun e => hxy (vec_injective ha e)))

def collisions {X Ω Y : Type} [Fintype Ω] (k : Ω → X → Y) (S : Finset X) :=
  univ.filter fun z => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ k z x = k z y

theorem seeded_list {ℓ : E[X] →ₗ[E] E} {A B : E} (ha : A ≠ 0) (form : Form ℓ A B)
    (r : ℕ) (w : E × (Fin r → E) → Msg E n → Msg E n) (S : Finset (Msg E n)) :
    (collisions (key n r ℓ w) S).card ≤
      S.card.choose 2 * (Fintype.card (Fin r → E) * (n+n+1)) :=
  Seed.list_bound (key n r ℓ w) S _ (fun _ _ _ _ hxy => seeded_pair ha form r w hxy)

theorem theorem44 [NeZero n] (ℓ : E[X] →ₗ[E] E) :
    (∀ d ≤ 3, ∀ j : Fin n → E[X], Degree.Allowed j d → Degree.Invariant j ℓ →
        ∀ w₀ w₁ u, ℓ (Degree.reply j w₀ w₁ u u) = 0) ∧
    (Attainable n ℓ ↔ ∃ A B, A ≠ 0 ∧ Form ℓ A B) ∧
    (∀ A B, A ≠ 0 → Form ℓ A B → ∀ (r : ℕ),
      (∀ z : E × (Fin r → E), Degree.Allowed (J (H n r z)) 4 ∧
        Degree.Invariant (J (H n r z)) ℓ) ∧
      ∀ (w : E × (Fin r → E) → Msg E n → Msg E n) (x y : Msg E n), x ≠ y →
        (univ.filter fun z => key n r ℓ w z x = key n r ℓ w z y).card ≤
          Fintype.card (Fin r → E) * (n+n+1)) :=
  ⟨fun _ hd _ ha hi => Degree.degree_le_three_blind hd ha hi, classification ℓ,
    fun _ _ ha form r => ⟨fun _ =>
      ⟨Degree.correction_allowed _ _, Degree.quartic_invariant form _ _⟩,
      fun w _ _ hxy => seeded_pair ha form r w hxy⟩⟩

end CST2.Early
#print axioms CST2.Early.score_eq
#print axioms CST2.Early.classification
#print axioms CST2.Early.seeded_pair
#print axioms CST2.Early.seeded_list
#print axioms CST2.Early.theorem44
