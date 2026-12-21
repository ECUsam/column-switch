import RowSpan
import Eliminate
import Mathlib.Tactic.Ring

/-! Appendix A.3. The seed dependence in an adjusted reply has a
direction part, a linear batch term and a constant. The same reply
must work at all points of one witness. -/
open Module Finset
noncomputable section
namespace CST2.Fit
open RowSpan
set_option maxHeartbeats 650000

variable {E P V : Type} [Field E] [AddCommGroup V] [Module E V]
  {R m j : ℕ}

def fits (first : Bool) (r : P → E) (y : P → V)
    (D : (Fin m → E) →ₗ[E] ((V →ₗ[E] E) × (V →ₗ[E] E)))
    (B : (Fin R → E) →ₗ[E] (P → E)) (b : P → E)
    (z : Fin R → E) (g : Fin 4 → E) (x : P) : Prop :=
  (D (Eliminate.H m z)).1 (y x) + r x * (D (Eliminate.H m z)).2 (y x) + B z x - b x =
    g 0 + g 1 * r x + g 2 * (r x)^2 +
      g 3 * (if first then (1-2*r x)/(r x*(1-r x)) else 0)

def direction (r : P → E) (y : P → V)
    (D : (Fin m → E) →ₗ[E] ((V →ₗ[E] E) × (V →ₗ[E] E)))
    (w : Fin j → P) : (Fin m → E) →ₗ[E] (Fin j → E) where
  toFun h i := (D h).1 (y (w i)) + r (w i) * (D h).2 (y (w i))
  map_add' a b := by
    funext i
    simp only [map_add, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, Pi.add_apply]
    ring
  map_smul' c h := by
    funext i
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def quadratic (t : Fin j → E) : (Fin 3 → E) →ₗ[E] (Fin j → E) where
  toFun g i := g 0 + g 1*t i + g 2*(t i)^2
  map_add' a b := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c g := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def quartic (t : Fin j → E) : (Fin 4 → E) →ₗ[E] (Fin j → E) where
  toFun g i := g 0 + g 1*t i + g 2*(t i)^2 + g 3*((1-2*t i)/(t i*(1-t i)))
  map_add' a b := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c g := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def free (first : Bool) (t : Fin j → E) : Submodule E (Fin j → E) :=
  if first then LinearMap.range (quartic t) else LinearMap.range (quadratic t)

theorem free_dimension (first : Bool) (t : Fin j → E) :
    finrank E (free first t) ≤ if first then 4 else 3 := by
  cases first
  · change finrank E (LinearMap.range (quadratic t)) ≤ 3
    simpa only [finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_le (quadratic t)
  · change finrank E (LinearMap.range (quartic t)) ≤ 4
    simpa only [finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_le (quartic t)

theorem free_mem (first : Bool) (t : Fin j → E) (g : Fin 4 → E) :
    (fun i => g 0 + g 1*t i + g 2*(t i)^2 +
      g 3*(if first then (1-2*t i)/(t i*(1-t i)) else 0)) ∈ free first t := by
  cases first
  · change _ ∈ LinearMap.range (quadratic t)
    refine ⟨g ∘ Fin.castSucc, ?_⟩
    funext i
    simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero]
    rfl
  · exact ⟨g,rfl⟩


def tail (ℓ : (E × E × V) →ₗ[E] E) : V →ₗ[E] E :=
  ℓ.comp ((LinearMap.inr E E (E × V)).comp (LinearMap.inr E E V))

theorem unpack (ℓ : (E × E × V) →ₗ[E] E) (a : E) (u : V) :
    ℓ (1,a,u) = ℓ (1,0,0) + a * ℓ (0,1,0) + tail ℓ u := by
  change _ = ℓ (1,0,0) + a * ℓ (0,1,0) + ℓ (0,0,u)
  rw [← smul_eq_mul, ← map_smul, ← map_add, ← map_add]
  simp

theorem split_row (ℓ : ((E × E × V) × (E × E × V)) →ₗ[E] E)
    (a : E) (p : E × E × V) :
    ℓ (p,a • p) = ℓ (p,0) + a * ℓ (0,p) := by
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  simp

/-- For any linearly independent augmented witness the scalar dual
evaluations span all columns. The two message parts of the dual are
supplied by D. Its remaining four scalars give only a quadratic. -/
theorem full [FiniteDimensional E V] (first : Bool) (r : P → E) (y : P → V)
    (D : (Fin m → E) →ₗ[E] ((V →ₗ[E] E) × (V →ₗ[E] E)))
    (w : Fin j → P) (hd : Function.Surjective D)
    (hli : LinearIndependent E (doubled r (point r y) ∘ w)) :
    LinearMap.range (direction r y D w) ⊔ free first (r ∘ w) = ⊤ := by
  have hh : rows E (doubled r (point r y) ∘ w) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [dim_rows, finrank_span_eq_card hli, finrank_pi]
  apply Submodule.eq_top_iff'.mpr
  intro v
  have hm : v ∈ rows E (doubled r (point r y) ∘ w) := by rw [hh]; exact Submodule.mem_top
  obtain ⟨ℓ,rfl⟩ := hm
  let p := ℓ.comp (LinearMap.inl E (E × E × V) (E × E × V))
  let q := ℓ.comp (LinearMap.inr E (E × E × V) (E × E × V))
  obtain ⟨h,hD⟩ := hd (tail p, tail q)
  let g : Fin 4 → E := [p (1,0,0), p (0,1,0) + q (1,0,0), q (0,1,0), 0].get
  refine Submodule.mem_sup.mpr ⟨_,LinearMap.mem_range_self _ h,_,free_mem first (r ∘ w) g,?_⟩
  funext i
  let a := r (w i)
  let u := y (w i)
  change (D h).1 u + a*(D h).2 u +
    (p (1,0,0) + (p (0,1,0) + q (1,0,0))*a + q (0,1,0)*a^2 +
      0*(if first then (1-2*a)/(a*(1-a)) else 0)) =
     ℓ ((1,a,u), a • (1,a,u))
  rw [hD, split_row]
  change tail p u + a*tail q u + _ = p (1,a,u) + a*q (1,a,u)
  rw [unpack p a u, unpack q a u]
  ring

/-- A single seed-independent witness, allowing the reply to depend
on the entire seed. The direction lemma is an explicit input. -/
theorem bound [Fintype E] [FiniteDimensional E V] (first : Bool) (r : P → E) (y : P → V)
    (D : (Fin m → E) →ₗ[E] ((V →ₗ[E] E) × (V →ₗ[E] E)))
    (B : (Fin R → E) →ₗ[E] (P → E)) (b : P → E) (w : Fin j → P)
    (dir : Eliminate.Direction E m R) (hd : Function.Surjective D)
    (hj : j ≤ R + (if first then 4 else 3))
    (hli : LinearIndependent E (doubled r (point r y) ∘ w))
    (S : Finset (Fin R → E))
    (hs : ∀ z ∈ S, ∃ g, ∀ i, fits first r y D B b z g (w i)) :
    (S.card : ℚ) ≤ Eliminate.cost (Fintype.card E) m (j-(if first then 4 else 3)) *
      Fintype.card (Fin R → E) := by
  let Bw : (Fin R → E) →ₗ[E] (Fin j → E) :=
    { toFun := fun z i => B z (w i)
      map_add' := by intro a b; funext i; simp
      map_smul' := by intro a b; funext i; simp }
  apply Eliminate.bound dir hj (direction r y D w) (free first (r ∘ w))
    (free_dimension ..) (full first r y D w hd hli) Bw (b ∘ w) S
  intro z hz
  obtain ⟨g,hg⟩ := hs z hz
  convert free_mem first (r ∘ w) g using 1
  funext i
  exact hg i

end CST2.Fit
#print axioms CST2.Fit.free_dimension
#print axioms CST2.Fit.free_mem
#print axioms CST2.Fit.unpack
#print axioms CST2.Fit.split_row
#print axioms CST2.Fit.full
#print axioms CST2.Fit.bound
