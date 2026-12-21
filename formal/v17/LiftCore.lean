import ParentBudget
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Abstract coordinates for Corollary 4.3. The projection equivalence keeps
the sampling measure exact. Uniform samples on each side include zero.
The scalar and vector evaluation equations are linked before any claims.
-/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.Lift

variable {F I M V K U C : Type} [Field F] [Field K] [Module F K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module K U]

structure Chart (F K V U : Type) [Field F] [Field K] [Module F K]
    [AddCommGroup V] [Module F V] [AddCommGroup U] [Module K U] where
  emb : V ↪ U
  zero : emb 0 = 0
  res : (U →ₗ[K] K) ≃ (V →ₗ[F] K)
  pair : ∀ (p : U →ₗ[K] K) v, res p v = p (emb v)

structure Query (φ : Chart F K V U) (M : Type) [AddCommGroup M] [Module F M] where
  scalar : (M →ₗ[F] K) → K
  eval : (M →ₗ[F] V) → U
  commute : ∀ p X, scalar ((φ.res p).comp X) = p (eval X)
  value : U

variable {φ : Chart F K V U}

def Query.err (q : Query φ M) (X : M →ₗ[F] V) := q.value - q.eval X

def Query.pass (q : Query φ M) (p : U →ₗ[K] K) (x : M →ₗ[F] K) :=
  p q.value - q.scalar x

theorem Query.project (q : Query φ M) (p : U →ₗ[K] K) (X : M →ₗ[F] V) :
    q.pass p ((φ.res p).comp X) = p (q.err X) := by
  rw [pass, commute, err, map_sub]

/-- A zero fixed term allows the fully independent protocol. -/
def emptyQuery (φ : Chart F K V U) (M : Type) [AddCommGroup M] [Module F M] :
    Query φ M where
  scalar := fun _ => 0
  eval := fun _ => 0
  commute := by intros; exact (map_zero _).symm
  value := 0

variable [Fintype I]

/-- Use the same deterministic choice of interpolation map at all challenges. -/
def rep (F : Type) [Field F] [Module F M] [Module F V]
    (D : I → M) (Y : I → V) (s : Finset I) : M →ₗ[F] V :=
  if h : ∃ R : M →ₗ[F] (↥s →₀ F), (pack F D s).comp R = LinearMap.id then
    (pack F Y s).comp h.choose else 0

def vector (F : Type) [Field F] [Module F M] [Module F V]
    (D : I → M) (Y : I → V) (s : Finset I) : V :=
  if h : ∃ v ∈ resid F D Y s, v ≠ 0 then h.choose else 0

def direction (φ : Chart F K V U) (D : I → M) (Y : I → V) (s : Finset I) :=
  Submodule.span K {φ.emb (vector F D Y s)}

def recordsOne (_φ : Chart F K V U) (D : I → M) (Y : I → V) (T : ℕ) :=
  ((family (F := F) K D Y T).filter fun s => finrank F (resid F D Y s) = 1)

def onLine (φ : Chart F K V U) (D : I → M) (Y : I → V) (q : Query φ M)
    (s : Finset I) (y : U) : Prop :=
  y - q.eval (rep F D Y s) ∈ direction φ D Y s

def Good (φ : Chart F K V U) (D : I → M) (Y : I → V) (T m : ℕ)
    (q : Query φ M) : Prop :=
  ∀ y, (((recordsOne φ D Y T).filter fun s => onLine φ D Y q s y).image
    (direction φ D Y)).card ≤ m

variable [Fintype C]

/-- A weighted test with one fixed coefficient and independent remaining ones. -/
def Passed (q₀ : Query φ M) (q : C → Query φ M)
    (p : U →ₗ[K] K) (a : C → K) (x : M →ₗ[F] K) : Prop :=
  q₀.pass p x + ∑ i, a i * (q i).pass p x = 0

def Matches (q₀ : Query φ M) (q : C → Query φ M) (X : M →ₗ[F] V) : Prop :=
  q₀.eval X = q₀.value ∧ ∀ i, (q i).eval X = (q i).value

def Failure (D : I → M) (Y : I → V) (T : ℕ) (q₀ : Query φ M)
    (q : C → Query φ M) (p : U →ₗ[K] K) (a : C → K) : Prop :=
  ∃ x : M →ₗ[F] K, T ≤ (supp D (φ.res p ∘ Y) x).card ∧ Passed q₀ q p a x ∧
    ¬ ∃ X : M →ₗ[F] V, supp D Y X = supp D (φ.res p ∘ Y) x ∧
      x = (φ.res p).comp X ∧ Matches q₀ q X


omit [Fintype I] in
theorem vector_spec [FiniteDimensional F V] {D : I → M} {Y : I → V}
    {s : Finset I} (hs : finrank F (resid F D Y s) = 1) :
    vector F D Y s ∈ resid F D Y s ∧ vector F D Y s ≠ 0 := by
  have h : ∃ v ∈ resid F D Y s, v ≠ 0 := by
    by_contra! ha
    have hb : resid F D Y s = ⊥ := by
      apply le_bot_iff.mp
      intro v hv
      exact (Submodule.mem_bot F).mpr (ha v hv)
    rw [hb, finrank_bot] at hs
    contradiction
  rw [vector, dite_eq_left h]
  exact h.choose_spec

theorem rep_spec [Fintype F] [FiniteDimensional F M] {D : I → M} (Y : I → V)
    {T L : ℕ} (hL : ListBound F D T L) (hq : L < Fintype.card F)
    {s : Finset I} (hs : T ≤ s.card) :
    ∃ R : M →ₗ[F] (↥s →₀ F), (pack F D s).comp R = LinearMap.id ∧
       rep F D Y s = (pack F Y s).comp R := by
  have h : ∃ R : M →ₗ[F] (↥s →₀ F), (pack F D s).comp R = LinearMap.id :=
    LinearMap.exists_rightInverse_of_surjective _ (list_rank hL hq hs)
  exact ⟨h.choose, h.choose_spec, by rw [rep, dite_eq_left h]⟩

end CST2.Lift
#print axioms CST2.Lift.vector_spec
#print axioms CST2.Lift.rep_spec
#print axioms CST2.Lift.Query.project
